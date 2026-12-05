"""Exhaust sparse solution sets and verify deterministic filters and raw scan bytes."""

from collections import Counter
from itertools import combinations

from scan_permutation_text import runs
from scan_sparse_isolation import deterministic_queries, field, irreducible, masks_for_point, multiply
from scan_unique_isolation import compile_isolated


def parity(x):
    return bin(x).count("1") % 2


def main():
    stats = Counter()
    for d in range(1, 8):
        modulus = irreducible(d)
        q = 1 << d
        for a in range(1, q):
            assert {multiply(a, b, modulus) for b in range(q)} == set(range(q))
            stats["nonzero field multiplication permutations"] += 1
    for n in range(1, 5):
        domain = range(1 << n)
        for cap in range(1, min(len(domain), 7 if n < 4 else 4) + 1):
            degree, modulus = field(n, cap)
            q = 1 << degree
            evaluations = []
            for z in range(q):
                masks = masks_for_point(n, degree, modulus, z)
                evaluations.append([sum(parity(x & mask) << j for j, mask in enumerate(masks)) for x in domain])
            for s in range(1, cap + 1):
                for solution_set in combinations(domain, s):
                    for a in solution_set:
                        assert any(all(b == a or row[b] != row[a] for b in solution_set) for row in evaluations)
                        stats["selected words isolated on exhaustive sets"] += 1
            if n == 3 and cap == 3:
                clauses = [(1, 2), (-2, -3), (2, 3)]
                solutions = [x for x in domain if all(any(((x >> (abs(l)-1)) & 1) == (l > 0) for l in c)
                                                        for c in clauses)]
                assert 1 <= len(solutions) <= cap
                hits = []
                for z, row in enumerate(evaluations):
                    masks = masks_for_point(n, degree, modulus, z)
                    for target in range(q):
                        tables, labels = compile_isolated(n, clauses,
                            [(mask, (target >> j) & 1) for j, mask in enumerate(masks)])
                        expected = [x for x in solutions if row[x] == target]
                        got = []
                        for x in domain:
                            word = sum(((x >> i) & 1) << j for j, i in enumerate(labels))
                            if all(runs(table, word) for table in tables):
                                got.append(x)
                        assert got == expected
                        if len(got) == 1:
                            hits.extend(got)
                        stats["field filters on actual scan tables"] += 1
                assert set(hits) == set(solutions)
                assert len(list(deterministic_queries(n, cap, clauses))) == q*q
    for key, value in sorted(stats.items()):
        print(f"{key}: {value}")


if __name__ == "__main__":
    main()
