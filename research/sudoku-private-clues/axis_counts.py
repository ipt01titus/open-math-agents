"""Count horizontal masks by their three band ranks and total mobility score."""

from collections import defaultdict
from itertools import permutations
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT.parent / "sudoku-mixed-trades"))
from count import data, rows

BITS = 160


def make(w, dest):
    weights, _, geometry, *_ = data(w)
    bands = [line[0] for line in rows(w / "bands.txt")]
    files = list(rows(w / "score.txt"))
    assert [r[0] for r in files] == bands
    values = [[[0] * 55 for _ in range(28)] for c in range(44)]
    for c, i, f in rows(w / "fills.txt"):
        c, i, f = map(int, (c, i, f))
        raw = list(map(int, files[i][1:]))
        for k in range(28):
            for e in range(2 * k + 1):
                values[c][k][e] += f * raw[55 * k + e]
    assert [[sum(h) for h in c] for c in values] == geometry
    packed = [[sum(v << (BITS * e) for e, v in enumerate(h)) for h in c] for c in values]
    first = defaultdict(lambda: [0] * 28)
    for triple, v in weights.items():
        P = set(permutations(triple))
        assert not v % len(P)
        for a, b, c in P:
            weight = v // len(P)
            out = first[b, c]
            for i, n in enumerate(packed[a]):
                out[i] += weight * n
    with dest.open("w") as stream:
        for i in range(28):
            for j in range(i, 28):
                second = [0] * 44
                for (b, c), values in first.items():
                    second[c] += values[i] * packed[b][j]
                for k in range(j, 28):
                    v = sum(a * p[k] for a, p in zip(second, packed))
                    e = 0
                    while v:
                        v, x = divmod(v, 1 << BITS)
                        if x:
                            print(i, j, k, e, x, file=stream)
                        e += 1


if __name__ == "__main__":
    make(*map(Path, sys.argv[1:]))
