"""Cross-check the stream reductions with free witnesses and an independent 3-SAT solver."""

import argparse
import random
import subprocess
from collections import Counter
from itertools import chain
from math import isqrt

from scan_permutation_text import runs, serialized
from scan_rows_to_3sat import clause_at, clause_count, variable_count
from scan_stream_permutation import (
    EQ, IP, NE, THREE, encode, exact, fingerprint, fingerprint_setup, generate, routed_inner,
)


def records(data, order, width):
    for label in order:
        yield label, tuple((data >> (label * width + j)) & 1 for j in range(width))


def hard_order(m):
    u = isqrt(m)
    assert u * u == m
    return tuple((u - 1 - i // u) * u + i % u for i in range(m))


def parity(x):
    return bin(x).count("1") % 2


def sat(binary, tables):
    rows = len(tables[0])
    def row(side, offset):
        return tables[side][offset]
    clauses = [clause_at(rows, row, (0, 0), ((0,), (0,)), j) for j in range(clause_count(rows))]
    formula = [f"p cnf {variable_count(rows)} {len(clauses)}"]
    formula.extend(" ".join(map(str, clause)) + " 0" for clause in clauses)
    out = subprocess.run([binary, "-q"], input="\n".join(formula) + "\n",
                         text=True, capture_output=True, check=False)
    assert out.returncode in (10, 20), (out.stderr, out.stdout)
    return out.returncode == 10


def check_layers(table):
    reachable = [{0}]
    for _, cols in table:
        reachable.append({col[q] for q in reachable[-1] for col in cols})
    # Two states are equivalent if their zero and one continuations both agree.
    classes = [True, False, False]
    interior = 0
    for i in reversed(range(len(table))):
        _, (zero, one) = table[i]
        signatures = [(classes[zero[q]], classes[one[q]]) for q in range(3)]
        labels = {signature: j for j, signature in enumerate(dict.fromkeys(signatures))}
        classes = [labels[signature] for signature in signatures]
        if i >= 2:
            assert len(reachable[i]) == len(set(classes)) == 3
            interior += 1
    return interior


def check_case(m, b, x, y, left, right, stats, brute=False, seeds=False, binary=None):
    for mode in (EQ, NE, IP, THREE):
        def sides():
            return records(x, left, b), records(y, right, b)
        tables = [list(generate(mode, side, m, b, rec)) for side, rec in enumerate(sides())]
        count = len(tables[0])
        assert all(sorted(j for j, _ in table) == list(range(count)) for table in tables)
        if mode == THREE:
            for table in tables:
                stats["three-state interior layers"] += check_layers(table)
        else:
            assert all(col[2] == 2 and max(col[:2]) <= 1
                       for table in tables for _, cols in table for col in cols)
        wire = "".join(encode(mode, m, b, *sides()))
        if mode in (IP, THREE) and isqrt(m)**2 == m and tuple(left) == hard_order(m) and list(right) == list(range(m)):
            stream = chain.from_iterable(bits for rows in sides() for _, bits in rows)
            assert wire == "".join(routed_inner(m, b, stream, mode))
            stats["physical one-pass compilations"] += 1
        w = count.bit_length()
        assert len(wire) == 2*w + 1 + 2*count*(w+12)
        assert wire == serialized(tables)
        truth = bool(parity(x & y)) if mode in (IP, THREE) else ((x == y) == (mode == EQ))
        assert exact(mode, m, b, (wire,)) == truth
        stats["exact external decisions"] += 1
        if brute:
            found = any(all(runs(table, word) for table in tables) for word in range(1 << count))
            assert found == truth
            stats["unrestricted witness enumerations"] += 1
        if binary:
            assert sat(binary, tables) == truth
            stats["unrestricted CaDiCaL decisions"] += 1
        if seeds and mode in (EQ, NE):
            domain, p = fingerprint_setup(m*b)
            assert domain >= 4*m*b and domain < p < 2*domain
            failures = sum(fingerprint(mode, m, b, (wire,), seed) != truth
                           for seed in range(domain))
            limit = 0 if x == y else m*b-1
            assert failures <= limit
            stats["fingerprint seeds"] += domain


def check_rectangles(stats):
    for h in range(1, 5):
        n = 1 << h
        row_masks = [sum(1 << y for y in range(n) if parity(x & y)) for x in range(n)]
        assert sum(bin(row).count("1") for row in row_masks) == (n-1) * (n//2)
        best = 0
        for chosen in range(1, 1 << n):
            common = (1 << n)-1
            for x, row in enumerate(row_masks):
                if chosen & (1 << x):
                    common &= row
            size = bin(chosen).count("1") * bin(common).count("1")
            best = max(best, size)
            stats["row subsets with maximal right rectangle"] += 1
        assert best == n//2


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cadical", help="path to a CaDiCaL executable")
    args = parser.parse_args()
    stats = Counter()
    rng = random.Random(9861205)
    for m, b in ((1, 1), (1, 3), (2, 1), (2, 2), (4, 1)):
        order = tuple(range(m))
        lhs = hard_order(m) if isqrt(m)**2 == m else tuple(reversed(order))
        for x in range(1 << (m*b)):
            for y in range(1 << (m*b)):
                check_case(m, b, x, y, lhs, order, stats, brute=True, seeds=(x <= 2))
    for m, b in ((3, 5), (4, 8), (9, 3), (16, 16)):
        for trial in range(12):
            left = list(range(m))
            right = list(range(m))
            if isqrt(m)**2 == m and trial % 2 == 0:
                left = hard_order(m)
            else:
                rng.shuffle(left)
                rng.shuffle(right)
            x = rng.getrandbits(m*b)
            y = x if trial % 4 == 0 else rng.getrandbits(m*b)
            check_case(m, b, x, y, left, right, stats, binary=args.cadical)
    check_rectangles(stats)
    for k, v in sorted(stats.items()):
        print(f"{k}: {v}")


if __name__ == "__main__":
    main()
