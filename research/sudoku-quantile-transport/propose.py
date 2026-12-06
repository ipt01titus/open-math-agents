"""Use the unpriced part of each global rank variable to propose new joint cuts."""

from collections import Counter, defaultdict
from fractions import Fraction as Q
import json


def propose(s, entries, dest):
    from flow import shape_id

    def tup(x):
        return tuple(map(tup, x)) if isinstance(x, (list, tuple)) else x

    paid = Counter()
    shared = Counter()
    native = defaultdict(lambda: [Counter(), Counter()])
    for k, n, d in entries:
        k = tup(k)
        q = Q(n, d)
        for v, c in s.rows[k][0].items():
            paid[v] += q * c
            if k[0] == "kk" and v[0] == "y":
                shared[v] += q * c
        if k[0] == "kk":
            for bucket, coeff in zip(native[k[1:3]], k[3:]):
                for j, t in coeff:
                    bucket[j] += t * q
    proposals = set()

    def add(r, i, w, p):
        if not w or max(w.values()) <= 0:
            return
        peak = max([*w.values(), *p.values()])
        scale = 10**12 / peak

        def encode(values):
            return tuple(
                (j, round(v * scale))
                for j, v in sorted(values.items())
                if round(v * scale) > 0
            )

        a, b = encode(w), encode(p)
        if a and (b or len(a) > 1):
            proposals.add((r, i, a, b))

    for r in range(2, 18):
        for i in range(r, 19):
            w, p = native.get((r, i), [{}, {}])
            debt = {}
            for j in range(2, 20):
                v = ("y", shape_id(tuple(sorted((r, i, j)))))
                z = max(Q(0), s.objective.get(v, 0) - paid[v])
                if z and s.caps.get(v, 0) > 0:
                    debt[j] = z
            transposed = {}
            for j in range(2, 20):
                v = ("y", shape_id(tuple(sorted((r, i, j)))))
                price = shared[v] + debt.get(j, 0)
                if price and s.caps.get(v, 0):
                    transposed[j] = price
            if len(transposed) > 1:
                add(r, i, transposed, {})
                if w:
                    for part in [Q(1, 4), 1]:
                        joined = Counter(w)
                        for j, z in transposed.items():
                            joined[j] += part * z
                        add(r, i, joined, p)
                # A threshold in the third rank can avoid paying for ranks
                # that another orientation already covers inexpensively.
                for lower, upper in [(7, 12), (9, 14)]:
                    a = {j: z for j, z in transposed.items() if lower <= j <= upper}
                    if len(a) > 1:
                        add(r, i, a, p)
            if w:
                add(r, i, w, p)
                add(r, i, w, {})
            if len(debt) > 1:
                add(r, i, debt, {})
            if debt and w:
                for mult in [Q(1, 4), 1, 4]:
                    merged = Counter(w)
                    for j, v in debt.items():
                        merged[j] += mult * v
                    add(r, i, merged, p)
                # Balance rank budgets proportional to the residual times
                # their current caps. Positive coefficients are checked afresh.
                add(r, i, merged, {})
    dest.write_text(json.dumps(sorted(proposals), separators=(",", ":")) + "\n")


if __name__ == "__main__":
    raise SystemExit("use certify.py --propose")
