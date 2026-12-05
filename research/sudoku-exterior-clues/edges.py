"""Incidences from an accepted or rejected erasure mask into each endpoint class."""

from collections import defaultdict, Counter
from functools import lru_cache
from itertools import permutations
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT.parent / "sudoku-private-clues"))
from flow import SHAPES, state, shape_id

sys.path.insert(0, str(ROOT.parent / "sudoku-mixed-trades"))
from count import data, rows

BITS = 160
MASK = (1 << BITS) - 1
SLOPES = ((1, 0), (0, 1), (1, 1), (2, 1), (1, 2))


class Edges:
    def __init__(self, w):
        weights, native, geom, *_ = data(w)
        nband = 416
        r = [defaultdict(Counter) for _ in range(nband)]
        for band, k, a, b, z in rows(w / "returns.txt"):
            band, k, a, b, z = map(int, (band, k, a, b, z))
            assert 0 <= a <= a + b <= k <= 27 and z > 0
            r[band][k][a, b] = z
        pri = list(rows(w / "removable.txt"))
        loss = list(rows(w / "loss.txt"))
        fills = [tuple(map(int, x)) for x in rows(w / "fills.txt")]
        cache = {}
        for band, raw in enumerate(pri):
            assert raw[0] == loss[band][0]
            vals = list(map(int, raw[1:]))
            out = list(map(int, loss[band][1:]))
            for k in range(28):
                p = vals[28 * k : 28 * (k + 1)]
                g = vals[784 + 28 * k : 784 + 28 * (k + 1)]
                h = r[band][k]
                assert sum(h.values()) == sum(p) - sum(g)
                assert sum((a + b) * v for (a, b), v in h.items()) == sum(
                    e * (u - v) for e, (u, v) in enumerate(zip(p, g))
                )
                if k:
                    assert sum(a * v for (a, b), v in h.items()) == sum(
                        e * v for e, v in enumerate(out[28 * (k - 1) : 28 * k])
                    )
                for slope in SLOPES:
                    a, b = slope
                    dist = Counter()
                    for (n, j), v in h.items():
                        dist[a * n + b * j] += v
                    cache[band, k, slope] = sum(v << (BITS * j) for j, v in dist.items())
                cache[band, k, None] = sum(v << (BITS * e) for e, v in enumerate(g))
        self.native = {}
        for k in range(28):
            for m in (*SLOPES, None):
                v = [0] * 44
                for c, i, f in fills:
                    v[c] += f * cache[i, k, m]
                self.native[k, m] = v
        # The weights count ordered assignments of native band types after
        # restoring the permutations of a sorted triple.
        T = defaultdict(Counter)
        for t, weight in weights.items():
            P = set(permutations(t))
            assert weight % len(P) == 0
            for a, b, c in P:
                T[a, b][c] += weight // len(P)
        self.combined = {}
        for flags in ((1, 1), (0, 0), (0, 1), (1, 0)):
            A = geom if flags[0] else native
            B = geom if flags[1] else native
            tmp = defaultdict(lambda: [0] * 28)
            for (a, b), values in T.items():
                for c, z in values.items():
                    v = tmp[b, c]
                    for i, p in enumerate(A[a]):
                        v[i] += z * p
            for i in range(23):
                for j in range(23):
                    self.combined[flags, i, j] = [
                        sum(tmp[b, c][i] * B[b][j] for b in range(44)) for c in range(44)
                    ]

    @lru_cache(maxsize=16000)
    def spectrum(self, flags, i, j, k, slope):
        u = sum(a * b for a, b in zip(self.combined[flags, i, j], self.native[k, slope]))
        data = []
        while u:
            val = u & MASK
            data.append((len(data), val))
            u >>= BITS
        return [(e, v) for e, v in data if v]

    def arc(self, i, j, k, fa, fb):
        def var(q, flag):
            return state((i, j, q), (fa, fb, flag))

        return (
            var(k - 1, 1),
            var(k - 1, 0),
            var(k, 1),
            var(k, 0),
            ("y", shape_id(tuple(sorted((i, j, k))))),
        )

    def row(self, key, system):
        _, i, j, k, fa, fb, A, B, t, u = key
        assert (A, B) in SLOPES and 0 <= t <= A * k and 0 <= u <= max(A, B) * k
        fn, un, fk, uk, y = self.arc(i, j, k, fa, fb)
        assert all(v in system.caps for v in (fn, un, fk, uk))
        D = 28 - k
        terms = Counter()
        for v, c in ((fn, D * (A - B)), (un, D * B), (fk, u - t), (uk, -u), (y, t)):
            if system.caps.get(v, 0):
                terms[v] += c
        cap = sum(max(0, A * d - t) * n for d, n in self.spectrum((fa, fb), i, j, k, None))
        cap += sum(max(0, d - u) * n for d, n in self.spectrum((fa, fb), i, j, k, (A, B)))
        return ({v: c for v, c in terms.items() if c}, cap)
