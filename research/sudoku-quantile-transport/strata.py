"""Partition exterior class pairs by two literal full-domain rank densities."""

from collections import defaultdict
from fractions import Fraction
from math import factorial
from pathlib import Path
import sys


def build(base, triples, dest):
    data = base / "Pruefdaten"
    cat = data / "preceding/bands/preceding/base"
    fill = [
        tuple(map(int, l.split())) for l in (cat / "fills.txt").read_text().splitlines()
    ]
    orbit = [
        int(l.split()[1]) * factorial(9)
        for l in (cat / "bands.txt").read_text().splitlines()
    ]
    sizes = [0] * 44
    patterns = [0] * 44
    local = [[[0] * 28 for _ in range(2)] for _ in range(44)]
    native = {u: (a, w) for a, u, w in fill}
    assert len(native) == 416
    for line in (data / "compressed.txt").open():
        u, kind, d, *cap = map(int, line.split())
        if d != 27:
            continue
        a, w = native[u]
        for j, x in enumerate(cap):
            local[a][kind][j] += w * x
    for a, u, w in fill:
        sizes[a] += w
        patterns[a] += orbit[u]
    for a in range(44):
        assert patterns[a] % sizes[a] == 0
        patterns[a] //= sizes[a]
    tri = [tuple(map(int, l.split())) for l in triples.open()]
    keys = [(b, c) for b in range(44) for c in range(b, 44)]
    pol = {}
    for b, c in keys:
        pol[b, c] = [
            [
                sum(
                    local[b][s][i] * local[c][s][j - i]
                    for i in range(max(0, j - 27), min(27, j) + 1)
                )
                for j in range(55)
            ]
            for s in range(2)
        ]
    mass = defaultdict(int)
    for a, b, c, n in tri:
        mass[tuple(sorted((b, c)))] += patterns[a] * sizes[a] * n * sizes[b] * sizes[c]
    assert sum(mass.values()) == 6670903752021072936960

    def buckets(pairs, k, s, j):
        ordered = sorted(
            pairs,
            key=lambda bc: (Fraction(pol[bc][s][j], sizes[bc[0]] * sizes[bc[1]]), bc),
        )
        total = sum(mass[key] for key in ordered)
        bins = [[] for _ in range(k)]
        current = 0
        for key in ordered:
            i = min(k - 1, (2 * current + mass[key]) * k // (2 * total))
            bins[i].append(key)
            current += mass[key]
        return bins

    strata = {}
    for i, group in enumerate(buckets(keys, 4, 0, 16)):
        for j, sub in enumerate(buckets(group, 2, 1, 21)):
            for b, c in sub:
                strata[b, c] = strata[c, b] = 2 * i + j
    with (dest / "groupmap.txt").open("w") as out:
        for b in range(44):
            print(*(strata[b, c] for c in range(44)), file=out)
    norm = [0] * 352
    sums = [[0] * 110 for _ in norm]
    for a, b, c, n in tri:
        k = 8 * a + strata[b, c]
        v = patterns[a] * n
        norm[k] += v * sizes[b] * sizes[c]
        p, e = pol[tuple(sorted((b, c)))]
        for j, x in enumerate(p + e):
            sums[k][j] += v * x
    with (dest / "group-base.txt").open("w") as out:
        for k, n in enumerate(norm):
            print(k, n, *[(-(-x // n) if n else 0) for x in sums[k]], file=out)
    return norm


if __name__ == "__main__":
    build(*map(Path, sys.argv[1:]))
