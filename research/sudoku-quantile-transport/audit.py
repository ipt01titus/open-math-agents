"""Small exact controls for allocation order statistics and Boolean lifting."""

from fractions import Fraction
from itertools import combinations_with_replacement
from math import comb


def quantiles():
    checked = 0
    for n in range(1, 9):
        for values in combinations_with_replacement(range(5), n):
            for salt in range(3):
                # Deliberately relax different tail bounds in nonmonotone ways.
                down = [
                    min(n, sum(x <= t for x in values) + (3 * t + salt) % 3)
                    for t in range(5)
                ]
                up = [
                    min(n, sum(x >= t for x in values) + (2 * t + salt) % 3)
                    for t in range(5)
                ]
                breaks = sorted({0, n, *down, *[n - v for v in up]})
                w = [(17 * t * t + 29 * salt * t + 11 * n) % 23 for t in range(5)]
                total = 0
                for start, end in zip(breaks, breaks[1:]):
                    lower = max([0] + [t + 1 for t in range(5) if down[t] < start + 1])
                    upper = min([4] + [t - 1 for t in range(5) if n - up[t] >= end])
                    assert all(lower <= x <= upper for x in values[start:end])
                    total += (end - start) * max(w[lower : upper + 1])
                assert sum(w[x] for x in values) <= total <= n * max(w)
                checked += 1
    return checked


def boolean():
    checked = 0
    for d in range(5):
        sets = range(1 << d)
        for family in range(1 << len(sets)):
            hits = [x for x in sets if family >> x & 1]
            if any(x != y and x & y == x for x in hits for y in hits):
                continue
            for f in range(3):
                for h in range(d + f + 1):
                    endpoints = sum(
                        x.bit_count() == h and any(x & y == y for y in hits)
                        for x in range(1 << (d + f))
                    )
                    lhs = Fraction()
                    for y in hits:
                        j = y.bit_count()
                        layers = sum(
                            comb(d, k) * comb(f, h - k)
                            for k in range(max(j, h - f), min(d, h) + 1)
                        )
                        lhs += Fraction(layers, comb(d, j))
                    assert lhs <= endpoints
                    checked += 1
    return checked


if __name__ == "__main__":
    print("order-statistic tests", quantiles())
    print("Boolean antichain/endpoint tests", boolean())
