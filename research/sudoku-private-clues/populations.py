"""Count labelled endpoints with a specified number of locally private givens."""

from collections import defaultdict
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT.parent / "sudoku-box-operators"))
from ranks import table
from count import data, rows

BITS = 160
BASE = 1 << BITS


def make(work, destination):
    base, native, geom, *_ = data(work)
    vals = [l for l in rows(work / "removable.txt")]
    bands = [l[0] for l in rows(work / "bands.txt")]
    assert [l[0] for l in vals] == bands
    hists = [[[[0] * 10 for _ in range(28)] for c in range(44)] for f in range(2)]
    for c, i, f in rows(work / "fills.txt"):
        c, i, f = map(int, (c, i, f))
        raw = list(map(int, vals[i][1:]))
        assert len(raw) == 2 * 28 * 28
        for flag, classes in enumerate(hists):
            for k in range(28):
                for r in range(k + 1):
                    v = raw[784 * flag + 28 * k + r]
                    if v:
                        assert k - r <= 9
                        classes[c][k][k - r] += f * v
    plain, filtered = hists
    assert [[sum(h) for h in c] for c in plain] == native
    assert [[sum(h) for h in c] for c in filtered] == geom
    tagged = defaultdict(int)
    for (a, b, c), weight in base.items():
        for u, v, w in ((a, b, c), (b, a, c), (c, a, b)):
            tagged[u, v, w] += weight
    with destination.open("w") as stream:
        for name, frozen, variable in [
            ("single", geom, plain),
            ("local", geom, filtered),
            ("free", native, plain),
        ]:
            for e in range(10):
                out = table(base, frozen, [[p[e] for p in row] for row in variable])
                for (i, j, k), v in out.items():
                    if v:
                        print(name, i, j, k, e, v, file=stream)
        encoded = [
            sum(n << (BITS * (k + 82 * e)) for k, row in enumerate(c) for e, n in enumerate(row))
            for c in plain
        ]
        gather = defaultdict(int)
        for (u, v, w), weight in tagged.items():
            gather[u, w] += weight * encoded[v]
        two = [0] * 44
        for (u, w), value in gather.items():
            two[u] += value * encoded[w]

        def write_packed(kind, frozen, value, D, max_e):
            for e in range(max_e + 1):
                for k in range(82):
                    value, n = divmod(value, BASE)
                    if n:
                        assert e <= k <= D
                        print(kind, frozen, 0, k, e, n, file=stream)
            assert not value

        for i in range(28):
            write_packed("double", i, sum(t * g[i] for t, g in zip(two, geom)), 54, 18)
        all_summed = sum(t * p for t, p in zip(two, encoded))
        assert not all_summed % 3
        write_packed("total", 0, all_summed // 3, 81, 27)


if __name__ == "__main__":
    make(*map(Path, sys.argv[1:]))
