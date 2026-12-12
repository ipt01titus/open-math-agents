"""Finite tests for adaptive post-cut replay and sparse NAND table edits.

Python 3.9+, standard library only. Run with assertions enabled.
An address set and a Boolean truth table are both represented by bit masks.
"""
from itertools import combinations, product


def trees(n, depth):
    """All adaptive query trees of depth at most depth, including short paths."""
    yield None
    if depth:
        smaller = tuple(trees(n, depth - 1))
        for i in range(n):
            for left, right in product(smaller, repeat=2):
                yield (1 << i, left, right)


def trace(tree, table):
    """Record both address and answer. Equal traces reach the same leaf."""
    support, log = 0, []
    while tree is not None:
        bit, left, right = tree
        answer = bool(table & bit)
        support |= bit
        log.append((bit, answer))
        tree = right if answer else left
    return support, tuple(log)


def replay(n, depth):
    # We include even prefix pairs not simultaneously reachable in a single
    # program, since the implication uses only the masks and common suffix.
    universe = range(1 << n)
    weight = [bin(b).count("1") for b in universe]
    passed, changed = [0, 0, 0], [0, 0, 0]
    count = 0
    for tree in trees(n, depth):
        count += 1
        runs = [trace(tree, t) for t in universe]
        for x, y, px, py in product(universe, repeat=4):
            z = (x & px) | (y & ~px)
            hits = runs[z][0] & px
            conflicting = px & py & (x ^ y)
            edits = hits & (x ^ y)
            for r in (1, 2):
                if weight[hits] > r:
                    continue
                # Every <r-bit perturbation of y outside its prefix is
                # required to avoid the conflicting common prefix addresses.
                if any(runs[y ^ b][0] & conflicting for b in universe
                       if not b & py and weight[b] < r):
                    continue
                patched = y ^ edits
                assert not (patched ^ y) & py
                assert weight[patched ^ y] <= r
                assert runs[z] == runs[patched]
                passed[r] += 1
                changed[r] += int(patched != y)
    print(f"{n} addresses, depth <= {depth}: {count} trees, "
          f"{count * len(universe)**4} cases per r")
    for r in (1, 2):
        print(f"  r={r}: {passed[r]} meet hypotheses, {changed[r]} need edits")


def two_crossings():
    """Self-reread tags on unmodified inputs alone are inadequate for r=2."""
    a, b, e, c, f, d1, d2, d3 = range(8)

    def run(table):
        seen = []

        def read(i):
            seen.append(i)
            return bool(table & (1 << i))

        if read(b):
            live = read(e)
            read(a)
        else:
            read(c)
            read(f)
            live = True
        # Both live branches enter the same state, remembering no answers.
        accepted = (not live or read(d1) or read(d2) or read(d3)
                    or not read(a) or not read(b))
        prior, later = set(seen[:3]), set(seen[3:])
        assert len(seen) - len(set(seen)) <= 2
        return live, accepted, prior, later, prior & later

    x, y = 255, 0
    rx, ry = run(x), run(y)
    assert rx[:2] == ry[:2] == (True, True)
    assert rx[4] == ry[4] == set()
    assert rx[2] == {a, b, e} and ry[2] == {b, c, f}
    z = sum(1 << i for i in rx[2])
    assert not run(z)[1] and run(z)[4] == {a, b}
    assert b in run(y ^ (1 << a))[4]  # revealed only after one fresh edit
    rejected = 0
    for table in range(256):
        accepts = run(table)[1]
        if min(bin(table ^ t).count("1") for t in (x, y)) <= 2:
            assert accepts
        rejected += int(not accepts)
    assert rejected == 4
    print("Two-crossing counterexample: 256 inputs, 4 rejected, "
          "both radius-2 balls accepted, unmodified tags empty, splice rejected")


def nand_patches():
    """Append zero, one or two point toggles to a legal six-bit NAND circuit."""
    n = 6
    size, width = 1 << n, 4 * (n + 1)
    mask = (1 << size) - 1
    inputs = [sum(1 << i for i in range(size) if i & (1 << j))
              for j in reversed(range(n))]

    def evaluate(code):
        # Evaluate all physical addresses in parallel. Address bits are
        # big-endian and the bit at offset i of the result is table[i].
        assert len(code) % (2 * width) == 0 and len(code) <= (n + 1)**4
        wires = [0, mask] + inputs
        for start in range(0, len(code), 2 * width):
            left = int(code[start:start + width], 2)
            right = int(code[start + width:start + 2 * width], 2)
            assert max(left, right) < len(wires)
            wires.append(mask ^ (wires[left] & wires[right]))
        return wires[-1]

    def compile_table(points):
        gates = []

        def nand(i, j):
            gates.append((i, j))
            return n + 1 + len(gates)

        root = nand(2, n + 1)
        for point in points:
            literals = [idx if bit == "1" else nand(idx, idx)
                        for idx, bit in enumerate(format(point, f"0{n}b"), 2)]
            match = literals[0]
            for literal in literals[1:]:
                v = nand(match, literal)
                match = nand(v, v)
            both = nand(root, match)
            root = nand(nand(root, both), nand(match, both))
        assert len(gates) <= 1 + len(points) * (3 * n + 2)
        return "".join(format(i, f"0{width}b") for g in gates for i in g)

    base = mask ^ (inputs[0] & inputs[-1])
    count = 0
    for k in range(3):
        for points in combinations(range(size), k):
            toggles = sum(1 << i for i in points)
            assert evaluate(compile_table(points)) == base ^ toggles
            count += 1
    print(f"NAND edits: {count} codes, {size * count} evaluated output bits")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions for this check.")
    replay(2, 3)
    replay(3, 2)
    two_crossings()
    nand_patches()
