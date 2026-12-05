"""Finite marginal inequalities on the scores of a minimal puzzle and its transpose."""

from collections import defaultdict
from fractions import Fraction
from itertools import accumulate
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parent
OLD = ROOT.parent / "sudoku-private-clues"
sys.path.insert(0, str(OLD))
from flow import System, SHAPES, shape_id, perms


class Regions:
    def __init__(self, w, system):
        self.by_rank = defaultdict(list)
        for key in system.caps:
            if key[0] == "y":
                a = key[1]
                self.by_rank[sum(SHAPES[a])].append(a)
        for a in self.by_rank.values():
            a.sort()
        self.cdf = {}
        for label, file in [("in", "incoming-counts.txt"), ("out", "scorecounts.txt")]:
            counts = {a: [0] * (2 * k + 1) for k, states in self.by_rank.items() for a in states}
            for line in (w / file).open():
                i, j, k, e, v = map(int, line.split())
                a = shape_id((i, j, k))
                if a in counts:
                    counts[a][e] = v
            self.cdf[label] = {a: list(accumulate(h)) for a, h in counts.items()}

    def row(self, key, system):
        mode, label, k, cut, selectors = key
        shapes = self.by_rank[k]
        assert len(selectors) == len(shapes)
        terms = {}
        rhs = 0
        dist = self.cdf[label]

        def term(a, coef):
            if coef and system.caps["y", a]:
                terms["y", a] = coef * perms(SHAPES[a])

        if mode == "cdf":
            assert 0 <= cut < k
            for a, s in zip(shapes, selectors):
                assert 0 <= s < 4
                c = 1
                for bit, t in enumerate((cut, 2 * k - 1 - cut)):
                    if s >> bit & 1:
                        rhs += dist[a][t] * perms(SHAPES[a])
                    else:
                        c -= 1
                term(a, c)
        elif mode == "mean":
            for a, t in zip(shapes, selectors):
                assert 0 <= t <= 2 * k
                rhs += sum(dist[a][:t]) * perms(SHAPES[a])
                term(a, t - k)
        elif mode == "paircut":
            # If t_a+t_b >= 2k-1, every minimal puzzle in (a,b) has
            # horizontal score <=t_a or vertical score <=t_b.
            tabs = {a: e[0] for a, e in zip(shapes, selectors)}
            for a, (t, use) in zip(shapes, selectors):
                assert -1 <= t <= 2 * k and use in (0, 1)
                if use:
                    rhs += 2 * perms(SHAPES[a]) * (dist[a][t] if t >= 0 else 0)
                else:
                    term(a, -2)
            for i, a in enumerate(shapes):
                for b in shapes[i:]:
                    v = ("x", a, b)
                    if tabs[a] + tabs[b] >= 2 * k - 1 and system.caps.get(v, 0):
                        terms[v] = 1
        else:
            raise ValueError(mode)
        return terms, Fraction(rhs)


def build(work, interval, keys):
    tails = defaultdict(set)
    for r in keys:
        if r[0] == "tail":
            tails[r[1], r[2]].add((r[3], r[4]))
    system = System(work, interval, keys, tails)
    reg = Regions(work, system)
    for r in keys:
        if r[0] in ("cdf", "mean", "paircut"):
            system.rows[r] = reg.row(r, system)
    return system, reg
