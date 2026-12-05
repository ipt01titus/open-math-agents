"""One-band exterior generating functions, over every labelled Sudoku grid."""

from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import permutations
from math import comb
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT.parent / "sudoku-private-clues"))
from flow import GRIDS, SHAPES, state, shape_id, pivot
from certificate import read_system

sys.path.insert(0, str(ROOT.parent / "sudoku-mixed-trades"))
from count import data, rows


def aggregate(w, source, dest):
    weights, *_ = data(w)
    fills = defaultdict(Counter)
    for c, i, n in rows(w / "fills.txt"):
        fills[int(c)][int(i)] = int(n)
    sizes = {c: sum(h.values()) for c, h in fills.items()}
    mult = Counter()
    for t, n in weights.items():
        P = set(permutations(t))
        assert n % len(P) == 0
        for a, b, c in P:
            mult[a] += n // len(P) * sizes[b] * sizes[c]
    grids = Counter()
    for c, n in mult.items():
        for i, v in fills[c].items():
            grids[i] += n * v
    assert sum(grids.values()) == GRIDS
    bands = list(rows(w / "good.txt"))
    pop = Counter()
    passed = Counter()
    with source.open() as inp:
        for i, (name, *old) in enumerate(bands):
            for r in range(28):
                entry = inp.readline().split()
                assert len(entry) == 58 and entry[:2] == [name, str(r)]
                n, *v = map(int, entry[2:])
                assert n == int(old[r]) == v[0]
                pop[r] += grids[i] * n
                for j, q in enumerate(v):
                    assert 0 <= q <= n * comb(54, j)
                    if j:
                        assert q * j <= v[j - 1] * (55 - j)
                    passed[r, j] += grids[i] * q
        assert not inp.readline()
    with dest.open("w") as stream:
        for r in range(28):
            for j in range(55):
                print(r, j, pop[r] * comb(54, j), passed[r, j], file=stream)


class Exterior:
    def __init__(self, w):
        self.p = {
            (int(r), int(j)): Q(int(v), comb(54, int(j))) for r, j, _, v in rows(w / "exterior.txt")
        }
        self.rhs, _ = read_system(w)
        self.private = defaultdict(Counter)
        for tag, r, _, h, e, n in rows(w / "private.txt"):
            if tag == "double":
                self.private[int(r), int(h)][int(e)] = Q(int(n), 3)

    def row(self, key, system):
        _, r, l, h, e0, et, mode = key
        assert 0 <= r <= 27 and 0 <= e0 <= l <= h <= 54 and 0 <= et <= h and mode in (0, 1)

        def denominator(j):
            return comb(h - e0, h - j)

        def weight(j):
            return Q(comb(h, h - j), denominator(j))

        def payload(e):
            return max(Q(comb(h - e, h - j), denominator(j)) for j in (l, h))

        terms = Counter()
        for j in range(l, h + 1):
            c = weight(j) / comb(54, j)
            for i in range(max(0, j - 27), j // 2 + 1):
                y = ("y", shape_id(tuple(sorted((r, i, j - i)))))
                if system.caps.get(y, 0):
                    terms[y] += (1 if 2 * i == j else 2) * c
        price = payload(et)
        cap = weight(l) * (self.p[r, l] - self.p[r, h])
        cap += sum(n * max(0, payload(e) - price) for e, n in self.private[r, h].items()) / comb(
            54, h
        )
        if mode == 0:
            cap += price * self.p[r, h]
        else:
            c = price / comb(54, h)
            for i in range(max(0, h - 27), h // 2 + 1):
                j = h - i
                var = state((r, i, j), (1, 0, 0))
                multi = 1 if i == j else 2
                if var in system.caps:
                    terms[var] -= c * multi
                else:
                    cap += c * multi * self.rhs["twoend", i, j, r] / pivot(i, j)
        return {v: c for v, c in terms.items() if c and system.caps.get(v, 0)}, cap
