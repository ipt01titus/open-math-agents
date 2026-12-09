"""Factorized binary polynomial queries for the common-pair predicate.

The strategy observes only the answer bit returned by ask. Query specifications
depend on n, d and earlier answers. An implementation of the oracle is separate.
"""
from typing import NamedTuple

from scan_permutation_text import runs, serialized


class Query(NamedTuple):
    kind: str
    start: int
    end: int
    middle: int = -1


def pair_decision(n, d, ask):
    if n < 0 or d < 1:
        raise ValueError("use a nonnegative pair count and a positive degree")
    s = d // 2
    pos = 0
    while pos < n:
        end = min(n, pos + (d if d % 2 else s))
        if end - pos <= s:
            clear = ask(Query("direct", pos, end))
        else:
            mid = pos + s
            flag = ask(Query("first", pos, end, mid))
            clear = ask(Query("one" if flag else "zero", pos, end, mid))
        if not clear:
            return True
        pos = end
    return False


def query_value(q, word):
    def clear(first, last):
        return not any((word >> (2*i)) & 3 == 3 for i in range(first, last))

    if q.kind == "direct":
        return clear(q.start, q.end)
    u, v = clear(q.start, q.middle), clear(q.middle + 1, q.end)
    x, y = ((word >> (2*q.middle + b)) & 1 for b in (0, 1))
    if q.kind == "first":
        return (x & u) ^ v
    if q.kind == "one":
        return (x & u) ^ u
    if q.kind == "zero":
        return (x & u) ^ (y & v)
    raise ValueError("unknown query")


def selector_scan(allowed):
    """The witness picks a nonempty subset of permitted positions."""
    if not allowed:
        raise ValueError("use at least one pair")
    out = []
    for i, flag in enumerate(allowed):
        columns = ((0, 1, 2), (1, 1, 2) if flag else (2, 2, 2))
        if i + 1 == len(allowed):
            columns = tuple(tuple(0 if q == 1 else 2 for q in col) for col in columns)
        out.append((i, columns))
    return out


def algebraic_degree(values):
    coeff = list(map(int, values))
    stride = 1
    while stride < len(coeff):
        for i in range(len(coeff)):
            if i & stride:
                coeff[i] ^= coeff[i ^ stride]
        stride *= 2
    return max((bin(i).count("1") for i, v in enumerate(coeff) if v), default=0)


def verify():
    cases = 0
    degree_checks = 0
    for n in range(1, 6):
        for d in range(1, 2*n + 3):
            used = set()
            peak = [0, 0]
            for word in range(1 << (2*n)):
                trace = []

                def ask(q):
                    trace.append(q)
                    return query_value(q, word)

                answer = pair_decision(n, d, ask)
                expected = any(((word >> (2*i)) & 3) == 3 for i in range(n))
                assert answer == expected
                peak[answer] = max(peak[answer], len(trace))
                used.update(trace)
                cases += 1
            assert peak == [(2*n + d - 1) // d] * 2
            for q in used:
                assert algebraic_degree([query_value(q, word)
                                         for word in range(1 << (2*n))]) <= d
                degree_checks += 1

    descriptions = 0
    for n in range(1, 5):
        sides = [selector_scan([(mask >> i) & 1 for i in range(n)])
                 for mask in range(1 << n)]
        for a, first in enumerate(sides):
            for b, second in enumerate(sides):
                assert bool(a & b) == any(runs(first, z) and runs(second, z)
                                          for z in range(1 << n))
                descriptions += 1
        # The lower bound survives queries on the serialized input: each of its
        # bit positions is a constant, an input coordinate, or its complement.
        strings = [serialized((table, sides[0])) for table in sides]
        strings_b = [serialized((sides[0], table)) for table in sides]
        columns = [tuple((a >> i) & 1 for a in range(1 << n)) for i in range(n)]
        allowed = set(columns) | {tuple(1-b for b in col) for col in columns}
        allowed |= {(0,) * (1 << n), (1,) * (1 << n)}
        for family in (strings, strings_b):
            projected = {tuple(map(int, col)) for col in zip(*family)}
            assert projected <= allowed
            assert all(col in projected or tuple(1-b for b in col) in projected for col in columns)
    return cases, degree_checks, descriptions


if __name__ == "__main__":
    print("decision/input comparisons, query degrees, scanner pairs:", verify())
