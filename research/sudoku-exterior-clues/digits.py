"""Count ordered digit masks by three band ranks and one incoming-supply cut."""

from collections import Counter, defaultdict
from itertools import permutations
from pathlib import Path
import sys

BITS = 82
LIMB = (1 << BITS) - 1
CUTOFF = 54
TRUNC = (1 << (BITS * CUTOFF)) - 1


def make(src, dest, columns):
    options = Counter()
    for line in src.open():
        h, k, cap, *scores = map(int, line.split())
        ranks = tuple(3 - ((h >> (3 * b)) & 7).bit_count() for b in range(3))
        assert sum(ranks) == k
        options[ranks, tuple(scores)] += 1

    # Hold the last digit out. At eight digits each distribution will be
    # queried at several exact thresholds, so unpack its 54 coefficients once.
    def enumerate_cut(col):
        hist = defaultdict(Counter)
        for (r, sc), m in options.items():
            z = sc[col] + 6
            assert z >= 0
            hist[r][z] += m
        groups = [
            (
                r,
                sum(c.values()),
                sum(v << (BITS * j) for j, v in c.items() if j < CUTOFF),
                sorted(c.items()),
            )
            for r, c in hist.items()
        ]
        # A base-32 triple is additive for the nine three-clue increments.
        data = {0: (1, 1)}
        for _ in range(8):
            nxt = {}
            for (a, b, c), n, poly, _ in groups:
                inc = (a << 10) + (b << 5) + c
                for key, (total, low) in data.items():
                    dest = key + inc
                    if max(dest >> 10, (dest >> 5) & 31, dest & 31) > 22:
                        continue
                    p, q = nxt.get(dest, (0, 0))
                    nxt[dest] = (p + n * total, q + (poly * low & TRUNC))
            data = nxt
        out = Counter()
        for key, (total, packed) in data.items():
            tail = [total]
            for j in range(CUTOFF):
                tail.append(tail[-1] - (packed & LIMB))
                packed >>= BITS
            assert not packed and tail[-1] >= 0
            for (a, b, c), _, _, items in groups:
                target = key + (a << 10) + (b << 5) + c
                if max(target >> 10, (target >> 5) & 31, target & 31) > 22:
                    continue
                out[target] += sum(m * tail[max(0, CUTOFF - j)] for j, m in items)
        return out

    best = {}
    for col in columns:
        out = enumerate_cut(col)
        for c in range(23):
            for b in range(c + 1):
                for a in range(b + 1):
                    t = (a, b, c)
                    bound = min(out[(r << 10) + (s << 5) + u] for r, s, u in permutations(t))
                    best[t] = min(best.get(t, bound), bound)
    with dest.open("w") as stream:
        for t, n in sorted(best.items()):
            print(*t, n, file=stream)


if __name__ == "__main__":
    make(Path(sys.argv[1]), Path(sys.argv[2]), list(map(int, sys.argv[3:])))


def tighten(work, system):
    from flow import GRIDS, SHAPES, perms

    layers = {
        tuple(map(int, L[:3])): int(L[3])
        for L in (s.split() for s in (work / "digit-caps.txt").open())
    }
    cap47 = 49479659898031321 * GRIDS
    rank47 = {}
    for v in system.caps:
        if v[0] != "y":
            continue
        s = SHAPES[v[1]]
        k = sum(s)
        if k > 47:
            system.caps[v] = 0
            continue
        if s in layers:
            system.caps[v] = min(system.caps[v], GRIDS * layers[s])
        if k == 47:
            system.caps[v] = min(system.caps[v], cap47 // perms(s))
            rank47[v] = perms(s)
    for v in system.caps:
        if v[0] == "x":
            a, b = v[1:]
            factor = 1 if a == b else 2
            system.caps[v] = min(
                system.caps[v], *(factor * perms(SHAPES[i]) * system.caps["y", i] for i in (a, b))
            )
    if rank47:
        system.rows["dense47",] = rank47, cap47
