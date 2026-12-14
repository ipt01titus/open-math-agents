"""Reproducible small checks. Run with Python 3.9+ and assertions enabled."""
from itertools import product
from random import Random


def xor_rank(rows):
    base = {}
    for x in rows:
        while x:
            k = x.bit_length()
            if k not in base:
                base[k] = x
                break
            x ^= base[k]
    return len(base)


def sections(t, g):
    domain = list(product(range(t), repeat=g))
    rows = [sum(1 << (j*t+x) for j, x in enumerate(a)) for a in domain]
    for mask in range(1, 1 << len(domain)):
        points = [i for i in range(len(domain)) if mask >> i & 1]
        rank = xor_rank(rows[i] for i in points)
        lower, bound = 1, 1
        for j in range(g):
            fibres = [[i for i in points if domain[i][j] == x] for x in range(t)]
            s = sum(bool(z) for z in fibres)
            lower += s-1
            bound *= s
            points = max(fibres, key=len)
        assert rank >= lower and bound >= bin(mask).count("1")
    return (1 << len(domain))-1


def chain(rows, cols, batch):
    # Whole bit-vectors evaluate each NAND simultaneously on every input.
    full = (1 << (rows*cols))-1
    row = [sum(1 << (i*cols+c) for c in range(cols)) for i in range(rows)]
    col = [sum(1 << (i*cols+c) for i in range(rows)) for c in range(cols)]
    nand = lambda a, b: full ^ (a & b)
    batches = [range(i, min(i+batch, rows)) for i in range(0, rows, batch)]
    start = sum(row[i] for j, block in enumerate(batches) if j % 2 == 0 for i in block)
    bank = [[full ^ sum(row[i] for l, i in enumerate(block) if not (mask >> l & 1))
             for mask in range(1 << len(block))] for block in batches]
    for target in range(full+1):
        out = 0
        for c in range(cols):
            acc = start
            for j, block in enumerate(batches):
                toggles = (len(batches)-j) % 2
                pattern = sum((((target >> (i*cols+c)) & 1) ^ toggles) << l
                              for l, i in enumerate(block))
                acc = nand(acc, bank[j][pattern])
            out = nand(nand(out, out), nand(acc, col[c]))
        assert out == target
    return full+1


def execute(tape, x, state):
    for i, maps in tape:
        state = maps[(x >> i) & 1][state]
    return state


def guard(tape, n):
    # Compute the least number of potential reset addresses exposed in
    # reverse order. For each word and its fixed bits, all residual outputs
    # must be constant or one affine parity bit for each initial state.
    depth = []
    for x in range(1 << n):
        fixed = 0
        for i, maps in reversed(tape):
            if any(a == b for a, b in maps):
                fixed |= 1 << i
            a, b = maps[(x >> i) & 1]
            if a == b:
                break
        depth.append(bin(fixed).count("1"))
        ys = [y for y in range(1 << n) if (y ^ x) & fixed == 0]
        values = {y: tuple(execute(tape, y, s) for s in (0, 1)) for y in ys}
        assert len(set(values.values())) <= 2
        for y in ys:
            z = list(values[x])
            for i in range(n):
                if (x ^ y) >> i & 1:
                    for s in (0, 1):
                        z[s] ^= values[x][s] ^ values[x ^ (1 << i)][s]
            assert tuple(z) == values[y]
    for h in range(n+1):
        bad = [x for x, d in enumerate(depth) if d > h]
        assert not bad or sum(len({(x >> i) & 1 for x in bad}) == 1 for i in range(n)) >= h


def main():
    if not __debug__:
        raise RuntimeError("Assertions are required")
    print("Nonempty sets checked for grouped rank", sum(sections(t, g) for t, g in [(2,3),(3,2),(4,2)]))
    print("NAND tables checked", sum(chain(*args) for args in [(4,4,1),(4,4,3),(5,2,2)]))
    op = list(product((0,1), repeat=2))
    moves = list(product(range(3), list(product(op, repeat=2))))
    rng = Random(173)
    for tape in product(moves, repeat=2):
        guard(tape, 3)
    for _ in range(1000):
        guard([rng.choice(moves) for _ in range(12)], 3)
    print("Two-state tapes checked", len(moves)**2 + 1000)


if __name__ == "__main__":
    main()
