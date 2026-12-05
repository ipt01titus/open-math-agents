"""Reproducible differential and finite cover checks. Run with NetworkX installed."""

import argparse
import subprocess
from functools import lru_cache
from itertools import combinations, product
from random import Random

from scan_linearization_graphs import (
    graph_products,
    lift_matching,
    matching_scans,
    pin_product_inputs,
    reads,
)
from scan_quadratic_joint import affine_space, combine, encode, evaluate, solve
from scan_rows_to_3sat import clause_at, clause_count, variable_count
from scan_symmetric_matching import equal_components, recognize, solve as match_solve


def trace_word(scans, w):
    point = sum(b << i for i, b in enumerate(w))
    next_bit = len(w)
    accepted = True
    for s, finals, rows in scans:
        for i, cols in rows:
            s = cols[w[i]][s]
            point |= int(s == 1) << next_bit
            point |= int(s == 2) << (next_bit + 1)
            next_bit += 2
        accepted &= s in finals
    return point, accepted


def arbitrary_scans(rng, m):
    scans = []
    for _ in range(2):
        order = list(range(m))
        rng.shuffle(order)

        def cols():
            return tuple(tuple(rng.randrange(3) for _ in range(3)) for _ in range(2))

        scans.append(
            (
                rng.randrange(3),
                {s for s in range(3) if rng.randrange(2)},
                [(i, cols()) for i in order],
            )
        )
    return scans


def check_trace():
    rng = Random(20261205)
    cases = feasible = impossible = exact_trace_checks = 0
    max_h = 0
    interior_yes = interior_no = 0
    for m in range(8):
        for trial in range(100):
            scans = arbitrary_scans(rng, m)
            mm, dim, polys = encode(scans)
            assert mm == m and dim == 5 * m and len(polys) == 4 * m + 2
            all_words = {}
            for w in product(range(2), repeat=m):
                point, accepted = trace_word(scans, w)
                assert accepted == all(not evaluate(p, point) for p in polys)
                if accepted:
                    all_words[w] = point
            if m <= 2 and trial < 16:
                expected = set(all_words.values())
                for point in range(1 << dim):
                    assert (point in expected) == all(
                        not evaluate(p, point) for p in polys
                    )
                    exact_trace_checks += 1
            word, h, count = solve(scans)
            assert (word is not None) == bool(all_words)
            assert word is None or word in all_words
            if h is None:
                assert count == 0 and not all_words
            else:
                assert h <= m and 1 <= count <= 2**h
                max_h = max(h, max_h)
                if word is None:
                    assert count == 2**h
                if 0 < h < m:
                    if word is None:
                        interior_no += 1
                    else:
                        interior_yes += 1
            feasible += bool(all_words)
            impossible += not all_words
            cases += 1
    assert interior_yes and interior_no
    print(
        f"arbitrary pairs {cases}, feasible {feasible}, infeasible {impossible}, "
        f"full ambient trace points {exact_trace_checks}, max h {max_h}, "
        f"0<h<m with yes/no {interior_yes}/{interior_no}"
    )


def check_elimination():
    rng = Random(17)
    cases = 0
    for d in range(8):
        for _ in range(100):
            rows = [
                (rng.randrange(1 << d), rng.randrange(2))
                for _ in range(rng.randrange(12))
            ]
            space = affine_space(d, rows)
            expected = {
                p
                for p in range(1 << d)
                if all((bin(p & a).count("1") % 2) == b for a, b in rows)
            }
            actual = (
                set()
                if space is None
                else {
                    space[0] ^ combine(space[1], i) for i in range(1 << len(space[1]))
                }
            )
            assert actual == expected
            cases += 1
    print("affine-system differential cases", cases)


def affine_flats(n):
    whole = range(1 << n)
    spaces = {frozenset({0})}
    layer = spaces
    for _ in range(n):
        layer = {
            s | frozenset(x ^ v for x in s) for s in layer for v in whole if v not in s
        }
        spaces = spaces | layer
    return {frozenset(x ^ v for x in s) for s in spaces for v in whole}


def graph_code(n, edges, x):
    return x | sum(
        (1 << (n + k))
        for k, (i, j) in enumerate(edges)
        if x & (1 << i) and x & (1 << j)
    )


def check_products():
    graphs = oriented_words = 0
    for n in range(5):
        possible = list(combinations(range(n), 2))
        flats = affine_flats(n)
        for mask in range(1 << len(possible)):
            edges = [e for i, e in enumerate(possible) if mask & (1 << i)]
            scans, owners = graph_products(n, edges)
            deg, port, pairs = recognize(scans)
            assert len(equal_components(deg, port, pairs)) == n + len(edges)
            assert len(owners) == len(scans[0]) and set(owners) == set(
                range(n + len(edges))
            )
            code = [graph_code(n, edges, x) for x in range(1 << n)]
            for bits in range(1 << (n + len(edges))):
                w = tuple((bits >> i) & 1 for i in owners)
                assert reads(scans, w) == (bits == code[bits & ((1 << n) - 1)])
                oriented_words += 1
            pieces = []
            for flat in flats:
                anchor = min(flat)
                if all(
                    code[a] ^ code[b] ^ code[anchor] == code[a ^ b ^ anchor]
                    for a in flat
                    for b in flat
                ):
                    pieces.append(sum(1 << a for a in flat))
            tau = min(
                bin(v).count("1")
                for v in range(1 << n)
                if all(v & ((1 << i) | (1 << j)) for i, j in edges)
            )
            assert max(bin(p).count("1") for p in pieces) == (1 << (n - tau))

            @lru_cache(None)
            def min_cover(remaining):
                if not remaining:
                    return 0
                anchor = remaining & -remaining
                return 1 + min(min_cover(remaining & ~p) for p in pieces if anchor & p)

            assert min_cover((1 << (1 << n)) - 1) == 1 << tau
            graphs += 1
    print(
        f"graph products: {graphs} exhaustive labeled graphs, {oriented_words} orientation assignments, exact covers checked"
    )


def perfect_sets(n):
    def generate(vertices):
        if not vertices:
            yield set()
            return
        a, *remaining = vertices
        for b in remaining:
            for tail in generate([v for v in remaining if v != b]):
                yield tail | {(a, b)}

    return generate(list(range(n)))


def check_matchings():
    graphs = witnesses = edge_candidates = 0
    for n in (0, 2, 4, 6, 8, 10):
        all_edges = list(combinations(range(n), 2))
        samples = (
            [all_edges]
            if n != 4
            else [
                [e for i, e in enumerate(all_edges) if mask & (1 << i)]
                for mask in range(64)
            ]
        )
        if n == 6:
            samples += [
                [e for e in all_edges if e[0] // 3 == e[1] // 3],
                [e for e in all_edges if e[0] == 0],
            ]
        for edges in samples:
            if len({v for e in edges for v in e}) != n:
                continue
            scans, linear = matching_scans(n, edges)
            deg, owners, pairs = recognize(scans)
            assert equal_components(deg, owners, pairs) == []
            possible = [s for s in perfect_sets(n) if s.issubset(edges)]
            if n <= 6:
                result = match_solve(scans)
                assert (result is not None) == bool(possible)
                if result is not None:
                    assert reads(scans, result)
            for s in possible:
                bits = [int(e in s) for e in edges]
                w = lift_matching(linear, bits)
                assert set(w) <= {0, 1} and reads(scans, w)
                witnesses += 1
            if n <= 6:
                for bits in product(range(2), repeat=len(edges)):
                    w = lift_matching(linear, bits)
                    passed = set(w) <= {0, 1} and reads(scans, w)
                    assert passed == (
                        set(e for e, b in zip(edges, bits) if b) in possible
                    )
                    edge_candidates += 1
            graphs += 1
    print(
        f"matching scans: {graphs} graphs, {witnesses} perfect matchings lifted, {edge_candidates} edge assignments tested"
    )


def parity_depth(dim, yes):
    """Minimax over every adaptive nonconstant parity question, memoized by cell."""
    universe = (1 << (1 << dim)) - 1
    cuts = [
        sum(1 << x for x in range(1 << dim) if bin(x & mask).count("1") % 2)
        for mask in range(1, 1 << dim)
    ]

    @lru_cache(None)
    def visit(cell):
        if not (cell & yes) or not (cell & (universe ^ yes)):
            return 0
        parts = {cell & cut for cut in cuts} - {cell, 0}
        return 1 + min(max(visit(a), visit(cell ^ a)) for a in parts)

    return visit(universe)


def input_bits(scans):
    # All row coordinates and headers are constant for a fixed graph.
    point = 0
    for table in scans:
        for _, cols in table:
            for column in cols:
                for s in column:
                    point = (point << 2) | s
    return point


def check_pinned(binary):
    graphs = cases = sat_yes = sat_no = 0
    for n in range(4):
        possible = list(combinations(range(n), 2))
        for mask in range(1 << len(possible)):
            edges = [e for i, e in enumerate(possible) if mask & (1 << i)]
            scans, owners = graph_products(n, edges)
            dim = n + len(edges)

            def instance(p):
                return pin_product_inputs(
                    scans, owners, [(p >> i) & 1 for i in range(dim)]
                )

            base = input_bits(instance(0))
            changes = [input_bits(instance(1 << i)) ^ base for i in range(dim)]
            assert all(changes)
            assert all(not (a & b) for a, b in combinations(changes, 2))
            yes = 0
            for point in range(1 << dim):
                raw = instance(point)
                assert input_bits(raw) == base ^ combine(changes, point)
                member = point == graph_code(n, edges, point & ((1 << n) - 1))
                yes |= int(member) << point
                assert reads(raw, tuple((point >> j) & 1 for j in owners)) == member
                if binary:
                    m = len(raw[0])
                    lines = ["p cnf %d %d" % (variable_count(m), clause_count(m))]

                    def row(s, i):
                        return raw[s][i]

                    for k in range(clause_count(m)):
                        c = clause_at(m, row, (0, 0), ({0}, {0}), k)
                        lines.append(" ".join(map(str, (*c, 0))))
                    run = subprocess.run(
                        [binary, "-q"],
                        input="\n".join(lines) + "\n",
                        text=True,
                        capture_output=True,
                        timeout=60,
                    )
                    assert run.returncode == (10 if member else 20), run.stderr
                    sat_yes += member
                    sat_no += not member
                cases += 1
            tau = min(
                bin(v).count("1")
                for v in range(1 << n)
                if all(v & ((1 << i) | (1 << j)) for i, j in edges)
            )
            assert parity_depth(dim, yes) == tau + len(edges)
            periods = {
                u
                for u in range(1 << dim)
                if all(
                    ((yes >> x) ^ (yes >> (x ^ u))) & 1 == 0 for x in range(1 << dim)
                )
            }
            incident = {v for e in edges for v in e}
            assert len(periods) == 1 << (n - len(incident))
            graphs += 1
    print(
        f"pinned mixed inputs: {graphs} graphs, {cases} descriptions, exact minimax parity depths checked; unrestricted SAT yes/no {sat_yes}/{sat_no}"
    )


def check_matching_flats():
    maxima = {}
    for n in (2, 4, 6, 8):
        edges = list(combinations(range(n), 2))
        points = {
            sum(1 << i for i, e in enumerate(edges) if e in matching)
            for matching in perfect_sets(n)
        }
        # Vertex permutations act transitively on matchings, so one anchor suffices.
        origin = min(points)
        translated = {p ^ origin for p in points}
        level = {frozenset({0})}
        dim = -1
        while level:
            dim += 1
            following = set()
            for subspace in level:
                for v in translated - subspace:
                    shifted = {w ^ v for w in subspace}
                    if shifted <= translated:
                        following.add(subspace | shifted)
            level = following
        assert dim == n // 4
        maxima[n] = dim
    print("maximum affine matching dimensions", maxima)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument(
        "--cadical",
        help="also cross-check every pinned instance via its full trace CNF",
    )
    args = parser.parse_args()
    check_elimination()
    check_trace()
    check_products()
    check_matchings()
    check_pinned(args.cadical)
    check_matching_flats()
