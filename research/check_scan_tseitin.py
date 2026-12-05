"""Cross-check raw row tables, exact projected axioms and characteristic-two proofs."""

from collections import Counter
from itertools import combinations, product
from random import Random
from scan_parity_calculus import axiom_polynomial, refute, replay
from scan_tseitin_graph import ParityPair, simplify


def cubic_ring(n, rng):
    # A cycle plus a disjoint perfect matching; used for testing, with no expansion claim.
    ring = {tuple(sorted((i, (i + 1) % n))) for i in range(n)}
    nodes = list(range(n))
    while True:
        rng.shuffle(nodes)
        extra = {tuple(sorted((a, b))) for a, b in zip(nodes[::2], nodes[1::2])}
        if extra.isdisjoint(ring):
            return sorted(ring | extra)


def low_degree_model(pair, cnf):
    # Only the initial even state of each scanner is true.
    ones = {pair.m + 1, pair.m + 1 + 3 * (pair.m + 1)}
    for clause in cnf:
        if len(set(clause)) > 2 and all(-x not in clause for x in clause):
            poly = axiom_polynomial(clause)
            assert max(map(len, poly)) == 3
        else:
            assert any((abs(x) in ones) == (x > 0) for x in clause)


def test():
    rng = Random(13981)
    k4 = list(combinations(range(4), 2))
    two = k4 + [(u + 4, v + 4) for u, v in k4]
    pairs = words = no = certificates = projected = swapped = 0
    largest = (0, 0, 0)
    cases = [(k4, c) for c in product(range(2), repeat=4)]
    cases += [
        (two, c) for c in [(0,) * 8, (1, 0, 0, 0, 1, 0, 0, 0), (0, 0, 0, 0, 0, 1, 0, 0)]
    ]
    for n in (6, 8, 10, 16, 24, 32, 64):
        edges = cubic_ring(n, rng)
        for odd in (0, 1):
            c = [rng.randrange(2) for _ in range(n - 1)]
            cases.append((edges, c + [odd ^ (sum(c) % 2)]))
    for edges, charges in cases:
        pair = ParityPair(edges, charges)
        cnf = pair.cnf()
        assert len(cnf) == 20 * pair.m + 16
        sub = pair.projection()
        surviving = Counter(simplify(c, sub) for c in cnf)
        del surviving[None]
        assert set(surviving) == pair.source_clauses() and set(surviving.values()) == {
            1
        }
        projected += len(cnf)
        low_degree_model(pair, cnf)
        word, component = pair.solve()
        if word is not None:
            assert pair.accepts(word)
        else:
            assert component and sum(charges[v] for v in component) % 2
            no += 1
            steps, result = refute(pair, component)
            stats = replay(cnf, steps, result)
            assert stats[2] == 3 and stats[0] <= 110 * pair.m
            largest = max(largest, stats)
            certificates += 1
            # Verify the witness actually uses an inconsistent axiom set.
            if certificates == 1:
                bad = steps.copy()
                bad[result] = ("add", 0, 0)
                try:
                    replay(cnf, bad, result)
                except AssertionError:
                    swapped += 1
                else:
                    raise AssertionError("checker missed the corrupted final equation")
        if len(charges) == 4:
            matches = 0
            for w in product(range(2), repeat=pair.m):
                accepts = pair.accepts(w)
                algebra = all(
                    w[2 * e] == w[2 * e + 1] for e in range(len(edges))
                ) and all(
                    sum(w[i] for i in block) % 2 == charge
                    for block, charge in zip(pair.vertices, charges)
                )
                assert accepts == algebra
                matches += accepts
                words += 1
            assert bool(matches) == (word is not None)
            assert matches == (0 if sum(charges) % 2 else 8)
        pairs += 1
    assert swapped == 1
    print(
        f"{pairs} pairs, {no} infeasible; {projected:,} canonical clauses projected, {words:,} words checked."
    )
    print(
        f"{certificates} fully replayed PC refutations; largest by line count: {largest[0]:,} lines, "
        f"{largest[1]:,} monomial occurrences, degree {largest[2]}; corrupted proof rejected."
    )


if __name__ == "__main__":
    test()
