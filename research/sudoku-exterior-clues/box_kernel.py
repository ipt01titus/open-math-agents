"""Gram bounds using the matching condition on all givens of the marked box."""

import json
from itertools import zip_longest
from pathlib import Path
from kernels import root, positive_definite, DEN, ROOT


def labels(s):
    return [(e, w) for e in range(s + 1) for w in range(s - e + 1)]


def checked(name):
    values = json.loads((ROOT / "box-kernels.json").read_text())[name]
    out = {}
    for s in range(1, 9):
        L = labels(s)
        q = values[str(s)]
        assert len(q) == len(L) * (len(L) + 1) // 2
        for sign in (-1, 1):
            mat = []
            for i, (e, w) in enumerate(L):
                row = []
                for j, (f, v) in enumerate(L):
                    a, b = sorted((i, j))
                    row.append(q[b * (b + 1) // 2 + a] + sign * DEN * int(e <= v and f <= w))
                mat.append(row)
            positive_definite(mat)
        out[s] = q
    return out


def make_all(source, base, destinations):
    from contextlib import ExitStack

    with ExitStack() as stack:
        outputs = [
            (checked(name), scale, stack.enter_context(path.open("w")))
            for name, scale, path in destinations
        ]
        with source.open() as inp, base.open() as old:
            for a, b in zip_longest(inp, old):
                vals = iter(map(int, a.split()))
                gram = list(map(int, b.split()))[::6]
                assert len(gram) == 1000
                result = [[] for _ in outputs]
                for i, g in enumerate(gram):
                    s = i // 100
                    entries = []
                    if 1 <= s <= 8:
                        entries = [(next(vals), next(vals)) for _ in range(next(vals))]
                        assert sum(m for j, m in entries) == g
                    for row, (q, scale, _) in zip(result, outputs):
                        if 1 <= s <= 8:
                            num = sum(q[s][j] * m for j, m in entries)
                            row.append(root(num, DEN * scale**2))
                        else:
                            row.append(root(g, scale**2))
                assert next(vals, None) is None
                for row, (_, _, dest) in zip(result, outputs):
                    print(*row, file=dest)
