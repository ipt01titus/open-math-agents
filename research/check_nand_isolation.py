"""Finite checks for the ordered prefix-isolation argument.

Python 3.9+, standard library only. Tables are integers whose bit at index
i is the bit read at address i (least significant bit read first).
The toy residual languages below are separate from the NAND language.
"""
from functools import lru_cache, reduce
from itertools import permutations, product


def placements(h, b):
    """Each mask selects one coordinate in each of h control blocks."""
    return [sum(1 << (b * j + i) for j, i in enumerate(choice))
            for choice in product(range(b), repeat=h)]


def order_for(t, controls):
    """Pull selected controls down to the h lowest control positions."""
    return tuple(sorted(range(controls), key=lambda j: not (t & (1 << j))))


def permute(table, order, m):
    """order[j] gives the old control position used for new bit j."""
    mask = (1 << m) - 1
    old = [0]
    for j in order:
        old += [i | (1 << j) for i in old]
    return sum(((table >> (m * c)) & mask) << (m * i)
               for i, c in enumerate(old))


def circuit(r, h, b, x):
    """An explicit data DNF gated by h block disjunctions."""
    n = r + h * b
    gates = []

    def nand(i, j):
        gates.append((i, j))
        return n + 1 + len(gates)

    def negate(i):
        return nand(i, i)

    def both(i, j):
        return negate(nand(i, j))

    def either(i, j):
        return nand(negate(i), negate(j))

    data = [n + 1 - i for i in range(r)]
    terms = [reduce(both, (wire if a & (1 << i) else negate(wire)
                           for i, wire in enumerate(data)))
             for a in range(1 << r) if x & (1 << a)]
    output = reduce(either, terms) if terms else 0
    for j in range(h):
        block = (n + 1 - (r + j * b + i) for i in range(b))
        output = both(output, reduce(either, block))
    assert output == n + 1 + len(gates)
    return gates


@lru_cache(maxsize=None)
def wires(n):
    return [0, (1 << (1 << n)) - 1] + [
        sum(1 << i for i in range(1 << n) if i & (1 << j))
        for j in reversed(range(n))]


def evaluate(r, gates, order):
    """Permute initial control references and run the fixed-width NAND code."""
    n, width = r + len(order), 4 * (r + len(order) + 1)
    rename = {n + 1 - (r + old): n + 1 - (r + new)
              for new, old in enumerate(order)}
    code = "".join(format(rename.get(i, i), f"0{width}b")
                   for gate in gates for i in gate)
    assert len(code) == len(gates) * 2 * width <= (n + 1)**4
    values = wires(n).copy()
    for start in range(0, len(code), 2 * width):
        i = int(code[start:start + width], 2)
        j = int(code[start + width:start + 2 * width], 2)
        assert i < len(values) and j < len(values)
        values.append(values[1] ^ (values[i] & values[j]))
    return values[-1]


def base_table(r, h, b, x):
    blocks = [((1 << b) - 1) << (b * j) for j in range(h)]
    return sum(x << (c << r) for c in range(1 << (h * b))
               if all(c & block for block in blocks))


def cube(base, r, h, b, x, y):
    """Enumerate the tables obtained by toggling any subset of target slabs."""
    m = 1 << r
    tables = [base]
    for t in placements(h, b):
        # The preimage of the canonical prefix consists of c contained in t.
        footprint = sum(((1 << m) - 1) << (m * c) for c in range(1 << (h*b))
                        if c & ~t == 0)
        edited = []
        for table in tables:
            assert table & footprint == x << (m * t)
            new = table ^ ((x ^ y) << (m * t))
            assert new & footprint == y << (m * t)
            edited.append(new)
        tables += edited
    distinct = set(tables)
    assert len(distinct) == 1 << (b**h)
    return distinct


def nand_checks(r, h, b):
    m, controls = 1 << r, h * b
    length = (1 << h) * m
    prefix_mask = (1 << length) - 1
    targets = placements(h, b)
    count = edits = max_gates = 0
    for x in range(1 << m):
        base = base_table(r, h, b, x)
        gates = circuit(r, h, b, x)
        max_gates = max(max_gates, len(gates))
        assert evaluate(r, gates, range(controls)) == base
        for t in targets:
            order = order_for(t, controls)
            new = evaluate(r, gates, order)
            assert new == permute(base, order, m)
            assert new & prefix_mask == x << (length - m)
            count += 1
            # This target is outside every other prefix footprint.
            assert all(u == t or t & ~u for u in targets)
            inverse = tuple(order.index(i) for i in range(controls))
            for y in range(1 << m):
                if x == y:
                    continue
                replacement = (new & ~prefix_mask) | (y << (length - m))
                assert permute(replacement, inverse, m) == base ^ ((x ^ y) << (m * t))
                edits += 1
    n = r + controls
    print(f"n={n}, h={h}, b={b}: {count} permuted codes, {edits} inverse edits, "
          f"max {max_gates}/{(n+1)**3//8} gates")


def exact_residuals():
    """Tiny control-invariant languages at n=6. No sampling of continuations."""
    r, h, b = 2, 2, 2
    m, length = 1 << r, (1 << h) * (1 << r)
    prefixes = [v << (length - m) for v in range(1 << m)]
    mask = (1 << length) - 1
    orders = list(permutations(range(h * b)))
    swaps = [p for p in orders if any(p[i:i+2] == (i+1, i) and
             all(p[j] == j for j in range(h*b) if j not in (i, i+1))
             for i in range(h*b - 1))]
    assert len(swaps) == h * b - 1

    def residual(language, p):
        # A missing suffix rejects, so this set describes every continuation.
        return {word >> length for word in language if word & mask == p}

    sizes = {}
    for x, px in enumerate(prefixes):
        base = base_table(r, h, b, x)
        orbit = {permute(base, order, m) for order in orders}
        assert len(orbit) < 1 << (b**h)
        for y, py in enumerate(prefixes):
            if x == y:
                continue
            assert residual(orbit, px) != residual(orbit, py)
            # Close the orbit under the hypothetical residual equality and
            # the adjacent control transpositions generating all permutations.
            language, todo = orbit.copy(), list(orbit)
            while todo:
                word = todo.pop()
                more = [permute(word, order, m) for order in swaps]
                if word & mask in (px, py):
                    more.append(word ^ px ^ py)
                for other in more:
                    if other not in language:
                        language.add(other)
                        todo.append(other)
            assert residual(language, px) == residual(language, py)
            assert cube(base, r, h, b, x, y) <= language
            sizes[len(language)] = sizes.get(len(language), 0) + 1
    print(f"Toy languages: {sum(sizes.values())} ordered pairs, "
          f"all 16 edits per pair included. Closure sizes: {sorted(sizes.items())}")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions for this check.")
    for blocks in (2, 4, 5):
        nand_checks(2, blocks, 2)
    exact_residuals()
    family = cube(base_table(2, 4, 2, 3), 2, 4, 2, 3, 12)
    print(f"h=4, b=2, x=3, y=12: {len(family)} distinct subset edits")
