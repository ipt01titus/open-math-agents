"""Finite checks for the raw-scan matching algorithm and the parameter-preserving reduction."""

from itertools import combinations, product
from random import Random
from scan_symmetric_matching import (
    FANOUT,
    TRIPLES,
    block_columns,
    encode_cnf,
    equal_components,
    make_scans,
    read_block,
    recognize,
    solve,
)


def accepts(scans, word):
    return all(read_block(rows, [word[i] for i, _ in rows]) == 0 for rows in scans)


def brute(scans, pairs):
    for bits in product(range(2), repeat=len(pairs)):
        word = [0] * (2 * len(pairs))
        for (u, v), b in zip(pairs, bits):
            word[u] = word[v] = b
        if accepts(scans, word):
            return True
    return False


def verify(scans, want):
    word = solve(scans)
    assert (word is not None) == want
    if word is not None:
        assert accepts(scans, word)


def test():
    masks = []
    failed = []
    for mask in range(16):
        degrees = frozenset(i for i in range(4) if (mask >> i) & 1)
        for signs in TRIPLES:

            def given(w):
                return sum(a ^ s for a, s in zip(w, signs)) in degrees

            try:
                cols = block_columns(3, given)
            except ValueError:
                assert mask in (6, 11, 13)
                continue
            assert mask not in (6, 11, 13)
            assert all(
                read_block(tuple(enumerate(cols)), w) == (0 if given(w) else 2)
                for w in TRIPLES
            )
        (failed if mask in (6, 11, 13) else masks).append(degrees)
    count = 0
    pairs = [(0, 3), (1, 4), (2, 5)]
    for left, right, signs in product(masks, masks, TRIPLES):
        scans = make_scans([(left, (0, 0, 0)), (right, signs)], pairs)
        verify(scans, brute(scans, pairs))
        count += 1
    rng = Random(3854)
    for n in (2, 4, 6, 8):
        for _ in range(10):
            ports = list(range(3 * n))
            rng.shuffle(ports)
            pairs = list(zip(ports[::2], ports[1::2]))
            scans = make_scans(
                [(rng.choice(masks), rng.choice(TRIPLES)) for _ in range(n)], pairs
            )
            verify(scans, brute(scans, pairs))
            count += 1
    # Inconsistent signed equality self-loop forces rejection before matching.
    scans = make_scans(
        [(FANOUT, (0, 1, 0)), (FANOUT, (0, 0, 0))], [(0, 1), (2, 3), (4, 5)]
    )
    assert equal_components(*recognize(scans)) is None and solve(scans) is None
    samples = [
        [],
        [()],
        [(1,)],
        [(1,), (-1,)],
        [(1, -2, 3)],
        [(1, 2), (-2,)],
        [(1, 2, 1, -2)],
        [(1, 1, 1, 1), (-1,)],
        [(1, 2, 1, 2, 1, 2), (-1,), (-2,)],
    ]
    for k in range(3, 10):
        samples.append(
            [tuple((1 if j % 2 else -1) * (1 + j % 2) for j in range(k)), (2,)]
        )
    for formula in samples:
        scans = encode_cnf(formula)
        variables = sorted({abs(literal) for c in formula for literal in c})

        def satisfies(bits):
            values = dict(zip(variables, bits))
            return all(
                any(values[abs(literal)] == (literal > 0) for literal in c)
                for c in formula
            )

        want = any(satisfies(bits) for bits in product(range(2), repeat=len(variables)))
        components = equal_components(*recognize(scans))
        assert components is not None and len(components) == (
            0 if () in formula else len(variables)
        )
        verify(scans, want)
    print(
        f"16 degree masks × 8 sign patterns; {len(masks)} realizable masks, {len(failed)} excluded."
    )
    print(
        f"{count} matching decisions checked against full edge-word enumeration and returned witnesses."
    )
    print(
        f"{len(samples)} source CNFs through width nine, component counts and raw scan verdicts checked."
    )


def test_matching_obstruction():
    cases = both = 0
    for n in (3, 4, 5):
        edge_masks = [(1 << u) | (1 << v) for u, v in combinations(range(n), 2)]
        for graph in range(1 << len(edge_masks)):
            matchings = {0}
            for j, edge in enumerate(edge_masks):
                if (graph >> j) & 1:
                    matchings.update(
                        {used | edge for used in matchings if not (used & edge)}
                    )
            for hidden in range(1 << (n - 3)):
                required = hidden << 3
                feasible = {
                    used & 7 for used in matchings if used & required == required
                }
                cases += 1
                if 0 in feasible and 7 in feasible:
                    both += 1
                    assert any(x in feasible for x in (1, 3, 5))
    print(
        f"{cases:,} finite matching gadgets; {both:,} allow both extreme signatures, and all allow a mixed one."
    )


if __name__ == "__main__":
    test()
    test_matching_obstruction()
