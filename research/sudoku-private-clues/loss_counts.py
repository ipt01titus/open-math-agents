"""Contract the spectrum of one-cell exits with the other two native strips."""

from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT.parent / "sudoku-box-operators"))
from ranks import table
from count import data, rows


def make(work, destination):
    weights, native, geom, *_ = data(work)
    vals = list(rows(work / "loss.txt"))
    exits = list(rows(work / "exits.txt"))
    good = list(rows(work / "good.txt"))
    for v, e, g in zip(vals, exits, good, strict=True):
        assert v[0] == e[0] == g[0]
        for k in range(28):
            h = list(map(int, v[1 + 28 * k : 1 + 28 * (k + 1)]))
            assert sum(h) == int(g[1 + k]) and sum(i * z for i, z in enumerate(h)) == int(e[1 + k])
    hists = [[[0] * 28 for _ in range(28)] for c in range(44)]
    for c, i, n in rows(work / "fills.txt"):
        c, i, n = map(int, (c, i, n))
        raw = list(map(int, vals[i][1:]))
        for k in range(28):
            for e in range(28 - k):
                hists[c][k][e] += n * raw[28 * k + e]
            assert not any(raw[28 * k + 28 - k : 28 * (k + 1)])
    with destination.open("w") as stream:
        for name, frozen in [("unfiltered", native), ("filtered", geom)]:
            for e in range(28):
                out = table(weights, frozen, [[p[e] for p in row] for row in hists])
                for (i, j, k), v in out.items():
                    if v:
                        print(name, i, j, k, e, v, file=stream)


if __name__ == "__main__":
    make(*map(Path, sys.argv[1:]))
