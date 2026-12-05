"""Reproduce the exhaustive, fixed-seed, and obstruction checks using Python 3."""
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, product
from random import Random

from pnp_matching_core import (component_equations, high_vectors, maximum_matching,
                               occurrences, reduce_equations, solve, try_affine_split)


def totals(rows, assignment):
    return [sum(assignment[abs(lit)] == (lit > 0) for lit in row) for row in rows]


def check_formula(rows):
    by_name = occurrences(rows)
    names = sorted(by_name)
    high = [v for v in names if len(by_name[v]) >= 3]
    projected = set()
    sat = False
    for bits in product((False, True), repeat=len(names)):
        assignment = dict(zip(names, bits))
        counts = totals(rows, assignment)
        if all(n & 1 for n in counts):
            projected.add(sum(assignment[v] << i for i, v in enumerate(high)))
            sat |= all(n == 1 for n in counts)
    basis = reduce_equations(component_equations(rows, by_name, high))
    actual = [] if basis is None else list(high_vectors(len(high), basis))
    assert len(actual) == len(set(actual)) and set(actual) == projected, (rows, actual, projected)
    resolved, fast = try_affine_split(rows)
    if resolved:
        assert (fast is not None) == sat
        if fast is not None:
            assert set(fast) == set(names) and all(n == 1 for n in totals(rows, fast))
    answer = solve(rows)
    assert (answer is not None) == sat, (rows, sat, answer)
    if answer is not None:
        assert set(answer) == set(names) and all(n == 1 for n in totals(rows, answer))


def formula_suite():
    count = 0
    for variables, max_rows in ((2, 3), (3, 2)):
        alphabet = [sign * v for v in range(1, variables+1) for sign in (-1, 1)]
        rows = [r for n in range(4) for r in combinations_with_replacement(alphabet, n)]
        for size in range(max_rows + 1):
            for formula in combinations_with_replacement(rows, size):
                check_formula(formula)
                count += 1
    print("exhaustive signed formulas (suite entries)", count, flush=True)
    rng = Random(621903)
    for i in range(2500):
        width = rng.randrange(1, 8)
        rowcount = rng.randrange(1, 10)
        rows = [[rng.choice((-1, 1))*rng.randint(1, width) for _ in range(rng.randrange(1, 5))]
                for _ in range(rowcount)]
        check_formula(rows)
    print("additional fixed-seed signed formulas", 2500, flush=True)


def check_graph(adj):
    n = len(adj)
    mate = maximum_matching(adj)
    for i, j in enumerate(mate):
        assert j == -1 or (j in adj[i] and mate[j] == i)

    @lru_cache(None)
    def optimum(mask):
        if not mask:
            return 0
        head = (mask & -mask).bit_length() - 1
        tail = mask ^ (1 << head)
        return max([optimum(tail)] + [1 + optimum(tail ^ (1 << j))
                   for j in adj[head] if (tail >> j) & 1])

    assert sum(j != -1 for j in mate) == 2*optimum((1 << n)-1), adj


def graph_suite():
    count = 0
    for n in range(7):
        edges = list(combinations(range(n), 2))
        for mask in range(1 << len(edges)):
            adj = [[] for _ in range(n)]
            for j, (v,w) in enumerate(edges):
                if (mask >> j) & 1:
                    adj[v].append(w)
                    adj[w].append(v)
            check_graph(adj)
            count += 1
    print("all labeled simple graphs up to six vertices", count, flush=True)
    rng = Random(936501)
    for _ in range(500):
        n = rng.randrange(7, 15)
        density = rng.random()
        adj = [[] for _ in range(n)]
        for a,b in combinations(range(n), 2):
            if rng.random() < density:
                adj[a].append(b)
                adj[b].append(a)
        check_graph(adj)
    print("larger fixed-seed matching graphs", 500, flush=True)


def cyclic(k, signed):
    assert k >= 3
    rows = []
    for i in range(k):
        for j in range(3):
            a, b, c = 1+i, 1+k+i, 1+2*k+(i+j)%k
            if signed and (i,j) in ((0,0), (0,1), (1,0)):
                a, b, c = { (0,0):(-a,b,-c), (0,1):(a,-b,-c), (1,0):(-a,-b,c)}[i,j]
            rows.append((a,b,c))
    return rows


def families():
    for k in (3,4,5,8,12,20,40):
        positive, negative = cyclic(k,False), cyclic(k,True)
        bases = []
        for rows in (positive, negative):
            idx = occurrences(rows)
            assert all(len(ports) == 3 for ports in idx.values())
            bases.append(reduce_equations(component_equations(rows, idx, sorted(idx))))
        assert bases[0] == bases[1] and len(bases[0]) == 2*k-1
        for rows, expected in ((positive,True), (negative,False)):
            ready, witness = try_affine_split(rows)
            assert ready and (witness is not None) == expected
            if witness is not None:
                assert all(n == 1 for n in totals(rows,witness))
        if k <= 8:
            ans = solve(positive)
            assert ans and all(n == 1 for n in totals(positive,ans))
            assert solve(negative) is None
            names = list(range(1,3*k+1))
            for rows, expected in ((positive, (1 << k)+1), (negative, 0)):
                count = 0
                for vec in high_vectors(3*k, bases[0]):
                    assignment = {v: bool((vec >> i) & 1) for i,v in enumerate(names)}
                    count += all(n == 1 for n in totals(rows,assignment))
                assert count == expected
        if k == 3:
            check_formula(positive)
            check_formula(negative)
    print("cyclic ranks checked at k=3,4,5,8,12,20,40; exact counts at k=3,4,5,8",flush=True)
    print("automatic affine split decided both signs at all seven tested sizes", flush=True)
    for dimension in (3,4,5):
        points = list(range(1, 1 << dimension))
        lines = [(u,v,u^v) for u,v in combinations(points,2) if v < (u^v)]
        assert len(lines) == len(points)*(len(points)-1)//6
        resolved, answer = try_affine_split(lines)
        assert not resolved and answer is None and solve(lines) is None
        index = occurrences(lines)
        basis = reduce_equations(component_equations(lines, index, points))
        assert len(points)-len(basis) == dimension
    print("projective triples in dimensions 3,4,5: one-split recognizer unresolved; fallback UNSAT",flush=True)
    # Three odd lobes: split edge 0--1 of a K4; attach its new vertex to one center.
    edges = []
    for i in range(3):
        start = 1+5*i
        edges.extend((start+a,start+b) for a,b in combinations(range(4),2) if (a,b)!=(0,1))
        edges.extend([(start,start+4),(start+1,start+4),(0,start+4)])
    rows = [[] for _ in range(16)]
    for name,(u,v) in enumerate(edges,1):
        rows[u].append(name)
        rows[v].append(name)
    assert len(edges) == 24 and all(len(row)==3 for row in rows)
    by_name = occurrences(rows)
    assert reduce_equations(component_equations(rows,by_name,[])) == {}
    assert solve(rows) is None
    print("16-row cubic degree-two Tutte obstruction: parity consistent, no matching",flush=True)


if __name__ == "__main__":
    formula_suite()
    graph_suite()
    families()
