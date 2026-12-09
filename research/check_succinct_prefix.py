"""One fixed circuit evaluator, its bit-stream recognizer, and finite cross-checks."""
from copy import copy
from dataclasses import dataclass
from itertools import product


@dataclass(frozen=True)
class Circuit:
    r: int
    h: int
    gates: tuple
    output: int

    def value(self, u, v):
        wires = [0, 1]
        for word, width in ((u, self.r), (v, self.h)):
            wires.extend((word >> i) & 1 for i in range(width))
        for op, a, b in self.gates:
            x, y = wires[a], wires[b]
            wires.append({"00": x & y, "01": x | y, "10": x ^ y}[op])
        return wires[self.output]


FALSE = Circuit(0, 0, (), 0)
ALIASES = {
    "0": Circuit(1, 1, (("01", 2, 3),), 4),
    "1": Circuit(1, 1, (("10", 2, 3),), 4),
    "00": Circuit(1, 0, (), 2),
    "01": Circuit(0, 1, (), 2),
    "10": Circuit(0, 0, (), 1),
}


def decode(s):
    if s in ALIASES:
        return ALIASES[s]
    pos = 0

    def read_unary():
        nonlocal pos
        end = s.index("0", pos)
        value = end - pos
        pos = end + 1
        return value

    try:
        r, h = read_unary(), read_unary()
        gates = []
        while pos + 2 <= len(s):
            op = s[pos:pos + 2]
            pos += 2
            limit = 2 + r + h + len(gates)
            a = read_unary()
            if a >= limit:
                return FALSE
            if op == "11":
                return Circuit(r, h, tuple(gates), a) if pos == len(s) else FALSE
            b = read_unary()
            if b >= limit:
                return FALSE
            gates.append((op, a, b))
    except ValueError:
        pass
    return FALSE


def evaluate(n, code, address):
    """Output one addressed bit, without constructing other cells of the table."""
    if n < 4 or n % 2:
        return 0
    k = (n - 2) // 2
    if len(code) < 1 + k:
        return 0
    s = code[1:1 + k]
    circuit = decode(s)
    candidate = code[0] == "1"
    if len(code) != 1 + k + (circuit.r if candidate else 0):
        return 0
    zone, i = divmod(address, 1 << (2 * k))
    if zone == 0:
        return int(s[i]) if i < k else int(i == k)
    if zone == 1 and candidate:
        row, v = divmod(i, 1 << k)
        u = int(code[1 + k:] or "0", 2)
        return int(row == u and not circuit.value(u, v))
    return int(zone == 2 and i == 0 and candidate)


class Recognizer:
    def __init__(self, n):
        self.k = (n - 2) // 2 if n >= 4 and n % 2 == 0 else 0
        self.i = 0
        self.all_zero = True
        self.valid = bool(self.k)
        self.s = ""
        self.zero, self.chosen = True, False

    def feed(self, bit):
        self.all_zero &= not bit
        k = self.k
        if not self.valid:
            return self.all_zero
        zone, i = divmod(self.i, 1 << (2 * k))
        self.i += 1
        if zone == 0:
            if i < k:
                self.s += str(bit)
            else:
                self.valid = bit == (i == k)
                if i == k:
                    self.circuit = decode(self.s)
        elif zone == 1:
            row, v = divmod(i, 1 << k)
            if v == 0:
                self.row_zero = True
                self.row_exact = row < 1 << self.circuit.r
            self.row_zero &= not bit
            self.row_exact &= bit == (not self.circuit.value(row, v))
            z = self.zero and self.row_zero
            c = (self.chosen and self.row_zero) or (self.zero and self.row_exact)
            if v == (1 << k) - 1:
                self.zero, self.chosen = z, c
            self.valid = z or c
        elif zone == 2 and i == 0:
            self.valid = self.chosen if bit else self.zero
        else:
            self.valid = not bit
        return self.all_zero or self.valid


def words(k):
    return ["".join(w) for w in product("01", repeat=k)]


def language(n):
    k = (n - 2) // 2
    codes = [""]  # Every malformed code gives the all-zero table.
    if n >= 4 and n % 2 == 0:
        for s in words(k):
            codes.append("0" + s)
            codes.extend("1" + s + u for u in words(decode(s).r))
    return {tuple(evaluate(n, code, j) for j in range(1 << n)) for code in codes}


def full_check(n):
    tables = language(n)
    prefixes = {t[:i] for t in tables for i in range(len(t) + 1)}
    count = 0

    def walk(state, w):
        nonlocal count
        count += 1
        if len(w) < 1 << n:
            for bit in (0, 1):
                child = copy(state)
                p = w + (bit,)
                assert child.feed(bit) == (p in prefixes), (n, p)
                walk(child, p)

    assert () in prefixes
    walk(Recognizer(n), ())
    return count, len(tables)


def edits_check():
    n = 6
    tables = language(n)
    prefixes = {t[:i] for t in tables for i in range(len(t) + 1)}
    cases = set(tables)
    for t in tables:
        for i in range(len(t)):
            cases.add(t[:i] + (1 - t[i],) + t[i + 1:])
    for t in cases:
        state = Recognizer(n)
        for i, bit in enumerate(t, 1):
            assert state.feed(bit) == (t[:i] in prefixes)
    return len(cases), len(tables)


def circuit_check():
    def unary(i):
        return "1" * i + "0"

    # Explicit general-format encodings, independent of the short aliases.
    for r, h, op in [(1, 1, "01"), (1, 1, "10"), (0, 1, "00"), (1, 0, "10")]:
        a, b = 2, 1 + r + h
        out = 2 + r + h
        s = unary(r) + unary(h) + op + unary(a) + unary(b) + "11" + unary(out)
        phi = Circuit(r, h, ((op, a, b),), out)
        assert decode(s) == phi
        k = len(s)
        n = 2 + 2 * k
        zone = 1 << (2 * k)
        seed = "0" + s
        assert evaluate(n, seed, k) == 1 and evaluate(n, seed, 2 * zone) == 0
        silent = False
        for word in words(r):
            u = int(word or "0", 2)
            code = "1" + s + word
            assert evaluate(n, code, 2 * zone) == 1
            row = zone + (u << k)
            vals = []
            for v in range(1 << h):
                mark = evaluate(n, code, row + v)
                assert mark == 1 - phi.value(u, v)
                assert evaluate(n, code, zone + ((u ^ 1) << k) + v) == 0
                vals.append(mark)
            silent |= not any(vals)
        assert silent == any(all(phi.value(u, v) for v in range(1 << h))
                             for u in range(1 << r))


if __name__ == "__main__":
    for n in range(5):
        print(f"n={n}: checked prefix tree, (prefixes, legal tables) = {full_check(n)}")
    print("n=6: legal words and bit flips, (distinct cases, legal tables) =", edits_check())
    circuit_check()
    print("Four general-format circuit and reduction checks passed.")
