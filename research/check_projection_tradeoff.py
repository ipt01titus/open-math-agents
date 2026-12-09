"""Generate the grouped existential CNF and check its projection against disjoint pairs.

Physical variables are numbered from one, followed by k binary selector bits.
Each guard is false precisely on the auxiliary assignment selecting its bucket.
"""
from itertools import product


def bucket_cnf(n, k):
    if n < 0 or k < 0:
        raise ValueError("the pair and bit counts must be nonnegative")
    buckets = [[] for _ in range(1 << k)]
    for i in range(n):
        buckets[i % len(buckets)].append(i)
    clauses = []
    for z, group in enumerate(buckets):
        guard = tuple((2*n + j + 1) * (-1 if (z >> j) & 1 else 1) for j in range(k))
        for side in product((0, 1), repeat=len(group)):
            clauses.append(guard + tuple(2*i + b + 1 for i, b in zip(group, side)))
    return clauses


def holds(clause, assignment):
    return any(((assignment >> (abs(lit) - 1)) & 1) == (lit > 0) for lit in clause)


def check():
    assignments = 0
    for n in range(6):
        for k in range(4):
            clauses = bucket_cnf(n, k)
            failed = {}
            for data in range(1 << (2*n)):
                pairs = [(data >> (2*i)) & 3 for i in range(n)]
                signature = []
                can_extend = False
                for z in range(1 << k):
                    word = data | (z << (2*n))
                    bad = next((j for j, c in enumerate(clauses) if not holds(c, word)), None)
                    can_extend |= bad is None
                    signature.append(bad)
                assert can_extend == (3 in pairs)
                if all(v in (1, 2) for v in pairs):
                    assert tuple(signature) not in failed
                    failed[tuple(signature)] = data
                assignments += 1
            assert len(failed) == 1 << n
            assert (1 << n) <= len(clauses) ** (1 << k)
    for r in range(1, 7):
        assert len(bucket_cnf(2*r, 0)) == 1 << (2*r)
        assert len(bucket_cnf(2*r, 1)) == 1 << (r+1)
    return assignments


if __name__ == "__main__":
    print(f"Checked {check()} data assignments across 24 encodings and six even-size examples.")
