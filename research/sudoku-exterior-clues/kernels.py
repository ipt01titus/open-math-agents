"""Integer intersection-kernel certificates and exact strip norms."""

from itertools import zip_longest
from math import isqrt
from pathlib import Path
import json

DEN = 65536
ROOT = Path(__file__).resolve().parent


def types(n):
    return [
        (i, j, t)
        for i in range(1, n + 1)
        for j in range(i, n + 1)
        for t in range(max(0, i + j - n), i + 1)
    ]


def kind(a, b):
    i, j = sorted([a.bit_count(), b.bit_count()])
    return i, j, (a & b).bit_count()


def positive_definite(matrix):
    """Fraction-free symmetric elimination; check every leading principal minor."""
    a = [r.copy() for r in matrix]
    last = 1
    for k in range(len(a)):
        pivot = a[k][k]
        if pivot <= 0:
            raise ValueError("matrix is not positive definite")
        for i in range(k + 1, len(a)):
            for j in range(i, len(a)):
                q, rem = divmod(a[i][j] * pivot - a[k][i] * a[k][j], last)
                assert rem == 0
                a[i][j] = q
        last = pivot


def checked(policy):
    data = json.loads((ROOT / "kernels.json").read_text())[policy]
    coeff = {}
    for n in range(1, 7):
        row = data[str(n)]
        qs = dict(zip(types(n), row, strict=True))
        labels = range(1, 1 << n)
        for sign in (-1, 1):
            positive_definite(
                [[qs[kind(a, b)] + sign * DEN * int(bool(a & b)) for b in labels] for a in labels]
            )
        coeff[n] = row
    return coeff


def root(n, d):
    assert n >= 0 and d > 0
    q = isqrt(n // d)
    return q + int(q * q * d < n)


def norms(source, base, dest, policy, scale=4):
    weights = checked(policy)
    with source.open() as inp, base.open() as old, dest.open("w") as stream:
        for first, second in zip_longest(inp, old):
            moments = iter(map(int, first.split()))
            gram = list(map(int, second.split()))[::6]
            assert len(gram) == 1000
            values = []
            for ind, g in enumerate(gram):
                s = ind // 100
                if 3 <= s <= 8:
                    w = weights[9 - s]
                    v = [next(moments) for _ in w]
                    assert sum(v) == s * g
                    num = sum(a * b for a, b in zip(w, v))
                    values.append(root(num, DEN * s * scale**2))
                else:
                    values.append(root(g, scale**2))
            assert next(moments, None) is None
            print(*values, file=stream)
