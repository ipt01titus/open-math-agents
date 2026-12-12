"""Finite checks for the fixed-width NAND evaluator in P_ne_NP.R2.H3.R1."""
from dataclasses import dataclass
from itertools import product
from math import exp, prod


def bits(x, width):
    assert 0 <= x < (1 << width)
    return format(x, f"0{width}b")


@dataclass(frozen=True)
class Layout:
    groups: int
    rows: int
    columns: int

    def __post_init__(self):
        assert self.groups >= 1 and self.columns >= 1
        assert self.rows >= 2 and self.rows == 1 << (self.rows - 1).bit_length()

    @property
    def widths(self):
        return tuple((v - 1).bit_length() for v in (self.groups, self.rows, self.columns))

    @property
    def payload(self):
        return self.groups * self.rows * self.columns

    @property
    def domain(self):
        return 1 << sum(self.widths)

    def cost(self):
        """Gate count for a single chunk, including selectors and codebook."""
        d, m, c = self.widths
        decoder = lambda w: w + 4 * (1 << w) - 8 if w else 0
        patterns = self.columns + 2 * ((1 << self.columns) - 1)
        bank = self.rows * (1 << self.columns)
        return (decoder(m) + decoder(c) + patterns + bank + 1
                + self.groups * self.rows + d + 3 * ((1 << d) - 1))


def compile_words(layout, words):
    """Compile independent address chunks, then XOR their results with NANDs."""
    d, m, c = layout.widths
    count = len(words)
    assert count > 0 and all(0 <= word < 1 << layout.payload for word in words)
    expected = count * layout.cost() + 4 * (count - 1)
    used = count * (d + m + c)
    n = used + 1
    while expected > (n + 1) ** 3 // 8:
        n += 1
    gates = []

    def nand(a, b):
        wire = n + 2 + len(gates)
        assert 0 <= a < wire and 0 <= b < wire
        gates.append((a, b))
        return wire

    def neg(a):
        return nand(a, a)

    def indicators(start, width):
        leaves = [1]
        for j in range(start, start + width):
            literals = [neg(j), j]
            if j == start:
                leaves = literals
            else:
                leaves = [neg(nand(p, x)) for p in leaves for x in literals]
        return leaves

    def chunk(start, word):
        row = indicators(start + d, m)
        col = indicators(start + d + m, c)
        patterns = [0]
        for selector in col[:layout.columns]:
            opposite = neg(selector)
            patterns += [nand(neg(p), opposite) for p in patterns]
        bank = [[nand(r, p) for p in patterns] for r in row]
        initial = neg(start + d + m - 1)  # odd rows in one-based numbering
        mask = (1 << layout.columns) - 1
        outputs = []
        for _ in range(layout.groups):
            acc = initial
            for i in range(layout.rows):
                pattern = word & mask
                word >>= layout.columns
                if (layout.rows - i - 1) % 2:
                    pattern ^= mask
                acc = nand(acc, bank[i][pattern])
            outputs.append(acc)
        outputs += [0] * ((1 << d) - len(outputs))
        for j in reversed(range(start, start + d)):
            complement = neg(j)
            outputs = [nand(nand(complement, a), nand(j, b))
                       for a, b in zip(outputs[::2], outputs[1::2])]
        return outputs[0]

    cursor = n + 2 - used
    outputs = []
    for word in words:
        outputs.append(chunk(cursor, word))
        cursor += d + m + c
    result = outputs[0]
    for b in outputs[1:]:
        common = nand(result, b)
        result = nand(nand(result, common), nand(b, common))
    assert result == n + 1 + len(gates) and len(gates) == expected
    code = "".join(bits(i, 4 * (n + 1)) for gate in gates for i in gate)
    assert len(code) <= (n + 1) ** 4
    return n, code


def parse(n, code):
    """Out-of-range reads return false. A partial gate makes the whole table false."""
    w = 4 * (n + 1)
    if len(code) % (2 * w):
        return [], 0
    gates = []
    for start in range(0, len(code), 2 * w):
        limit = n + 2 + len(gates)
        pointers = [int(code[i:i + w], 2) for i in (start, start + w)]
        gates.append(tuple(i if i < limit else 0 for i in pointers))
    return gates, n + 1 + len(gates)


def value(addr, gates, root):
    wires = [0, 1, *map(int, addr)]
    for a, b in gates:
        wires.append(1 - (wires[a] & wires[b]))
    return wires[root]


def pack(n, gates, root):
    """Number reachable gates by first discovery. Retain one flag per input slot."""
    seen, flags, refs = {}, [], []

    def visit(i):
        seen[i] = n + 2 + len(seen)
        for child in gates[i - n - 2]:
            if child < n + 2 or child in seen:
                flags.append("0")
                refs.append(seen.get(child, child))
            else:
                flags.append("1")
                visit(child)

    if root < n + 2:
        refs.append(root)
    else:
        visit(root)
    g = len(seen)
    assert len(flags) == 2 * g and len(refs) == g + 1
    header = bits(g, ((n + 1) ** 3 // 8).bit_length() or 1)
    return header + "".join(flags) + "".join(bits(i, (n + 1 + g).bit_length()) for i in refs)


def unpack(n, code):
    """Rebuild the postorder gate list from the packed traversal."""
    size = ((n + 1) ** 3 // 8).bit_length() or 1
    g = int(code[:size], 2)
    width = (n + 1 + g).bit_length()
    assert len(code) == size + 2 * g + (g + 1) * width
    flags = iter(code[size:size + 2 * g])
    refs = iter(int(code[i:i + width], 2) for i in range(size + 2 * g, len(code), width))
    wires, gates = list(range(n + 2)), []

    def visit():
        slot = len(wires)
        wires.append(None)
        children = [visit() if next(flags) == "1" else wires[next(refs)] for _ in range(2)]
        assert None not in children
        wires[slot] = n + 2 + len(gates)
        gates.append(tuple(children))
        return wires[slot]

    root = visit() if g else next(refs)
    assert len(gates) == g and next(flags, None) is None and next(refs, None) is None
    return gates, root


def table(layout, words):
    """Evaluate every effective address, fixing unused high bits to zero."""
    n, code = compile_words(layout, words)
    raw = parse(n, code)
    packed = unpack(n, pack(n, *raw))
    answers = []
    for i in range(layout.domain ** len(words)):
        addr = bits(i, n)
        bit = value(addr, *raw)
        assert bit == value(addr, *packed)
        answers.append(bit)
    return tuple(answers)


def recover(layout, cells):
    """Recover only the payload, independently of all padded cells."""
    _, m, c = layout.widths
    word = 0
    for b in reversed(range(layout.groups)):
        for i in reversed(range(layout.rows)):
            for j in reversed(range(layout.columns)):
                index = (((b << m) + i) << c) + j
                word = 2 * word + cells[index]
    return word


def distance(xs, ys):
    return sum(x != y for x, y in zip(xs, ys))


def check(layout, count):
    """Check all tuples and all ordered tuple pairs for this finite model."""
    alphabet = range(1 << layout.payload)
    local = [table(layout, (w,)) for w in alphabet]
    assert all(recover(layout, cells) == w for w, cells in enumerate(local))
    tables = {}
    for words in product(alphabet, repeat=count):
        cells = table(layout, words) if count > 1 else local[words[0]]
        expected = tuple(sum(row) % 2 for row in product(*(local[w] for w in words)))
        assert cells == expected
        tables[words] = cells
    for x, y in product(tables, repeat=2):
        digits = [bin(a ^ b).count("1") for a, b in zip(x, y)]
        delta = sum(min(e, layout.payload - e) for e in digits)
        agreement = len(tables[x]) - 2 * distance(tables[x], tables[y])
        factors = [layout.domain - 2 * distance(local[a], local[b]) for a, b in zip(x, y)]
        assert agreement == prod(factors)
        bound = exp(-2 * delta / layout.domain)
        assert abs(agreement) / len(tables[x]) <= bound + 1e-14
    print(f"{layout}, chunks={count}: {len(tables)} tuples, {len(tables)**2} ordered pairs")


def boundaries():
    n = 4
    w = 4 * (n + 1)

    def gate(a, b):
        return bits(a, w) + bits(b, w)

    for code, expected in (("", lambda i: i % 2), ("1", lambda i: 0),
                           (gate(6, 1), lambda i: 1), (gate(2, 1) + "0", lambda i: 0),
                           (gate(0, 0) + gate(2, 2), lambda i: 1 - (i >> 3)),
                           (gate(2, 3) + gate(6, 6), lambda i: (i >> 2) == 3)):
        raw = parse(n, code)
        compact = unpack(n, pack(n, *raw))
        for i in range(1 << n):
            addr = bits(i, n)
            assert value(addr, *raw) == value(addr, *compact) == expected(i)
    assert value("", *parse(0, "")) == 1
    print("Empty, incomplete, out-of-range, dead and shared gates passed")


if __name__ == "__main__":
    check(Layout(1, 2, 1), 3)
    check(Layout(1, 2, 2), 2)
    check(Layout(1, 2, 3), 1)
    check(Layout(3, 2, 1), 1)
    check(Layout(1, 4, 1), 2)
    larger = Layout(3, 4, 3)
    for payload in (0, 1, (1 << larger.payload) - 1, 0xD4FB39C63):
        assert recover(larger, table(larger, (payload,))) == payload
    print("Simultaneous group and column padding passed")
    boundaries()
