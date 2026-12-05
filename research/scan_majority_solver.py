"""Recognize two bijunctive scan languages and decide joint acceptance.

Scan, Layer and compile_scans come from check_clock_scans.py in the same research directory.
Layer.occurrence is the input identifier. Every scan reads each identifier exactly once.
"""
from itertools import combinations, product
from random import Random

from check_clock_scans import Layer, Scan, compile_scans


def ids(scan):
    order = [layer.occurrence for layer in scan.layers]
    if set(order) != set(range(len(order))):
        raise ValueError("the scan order must be a permutation of the input positions")
    return range(len(order))


def possible(scan, pins):
    states = {scan.start}
    for layer in scan.layers:
        bits = (pins[layer.occurrence],) if layer.occurrence in pins else (0, 1)
        states = {layer.table[q][b] for q in states for b in bits}
    return any(q != 0 for q in states)


def majority_closed(scan):
    """Seek three accepted inputs whose coordinatewise majority is rejected."""
    ids(scan)
    states = {(scan.start,) * 4}
    triples = tuple((a, b, c, int(a+b+c >= 2)) for a, b, c in product(range(2), repeat=3))
    for layer in scan.layers:
        t = layer.table
        states = {(t[p][a], t[q][b], t[r][c], t[s][v]) for p, q, r, s in states
                  for a, b, c, v in triples}
    return not any(p and q and r and not s for p, q, r, s in states)


def forbidden(scan):
    """Forbidden unary/binary tuples. None represents an empty language, including arity zero."""
    vertices = ids(scan)
    if not possible(scan, {}):
        return None
    clauses = []
    for i in vertices:
        for a in range(2):
            if not possible(scan, {i: a}):
                clauses.append((2*i+a, 2*i+a))
    for i, j in combinations(vertices, 2):
        for a, b in product(range(2), repeat=2):
            if not possible(scan, {i: a, j: b}):
                clauses.append((2*i+a, 2*j+b))
    return clauses


def two_sat(n, forbidden_pairs):
    arcs = [[] for _ in range(2*n)]
    for p, q in forbidden_pairs:
        arcs[p].append(q ^ 1)
        arcs[q].append(p ^ 1)

    def reaches(start, target):
        stack, visited = [start], {start}
        while stack:
            p = stack.pop()
            if p == target:
                return True
            for q in arcs[p]:
                if q not in visited:
                    visited.add(q)
                    stack.append(q)
        return False

    return not any(reaches(2*i, 2*i+1) and reaches(2*i+1, 2*i) for i in range(n))


def solve(left, right):
    if ids(left) != ids(right):
        raise ValueError("different variable sets")
    if not majority_closed(left) or not majority_closed(right):
        raise ValueError("majority closure is required on each scan")
    first, second = forbidden(left), forbidden(right)
    return first is not None and second is not None and two_sat(len(left.layers), first + second)


def truth_scan(n, mask, order):
    """A small trie used only for exhaustive validation."""
    if n == 0:
        return Scan(mask & 1, ())
    states = 1 << n
    layers = []
    for index, var in enumerate(order):
        def step(q, b):
            code = q | (b << var)
            return (mask >> code) & 1 if index == n-1 else code
        layers.append(Layer(var, tuple((step(q, 0), step(q, 1)) for q in range(states))))
    return Scan(0, tuple(layers))


def closed_direct(n, mask):
    words = [u for u in range(1 << n) if (mask >> u) & 1]
    return all((mask >> ((a & b) | (a & c) | (b & c))) & 1
               for a, b, c in product(words, repeat=3))


if __name__ == "__main__":
    rng = Random(54073)
    relations = pairs = 0
    for n in range(4):
        closed = []
        for mask in range(1 << (1 << n)):
            scan = truth_scan(n, mask, rng.sample(range(n), n))
            check = majority_closed(scan)
            assert check == closed_direct(n, mask)
            if check:
                closed.append((mask, scan))
            relations += 1
        for m1, a in closed:
            for m2, b in closed:
                assert solve(a, b) == bool(m1 & m2)
                pairs += 1
    # In a three-literal clause all three singleton witnesses pass and their majority fails.
    # The variable-copy equality scan in the earlier unrestricted SAT reduction is closed.
    a,b = compile_scans(((1, 2, 3), (-1, 2, -3)))
    assert not majority_closed(a) and majority_closed(b)
    print(f"{relations} relations and {pairs} ordered pairs of closed relations verified")


def grid_scan(lines):
    layers = []
    for line in lines:
        for i, v in enumerate(line):
            # 0 = failed, 1 = previous bit was one, 2 = previous bit was zero.
            first = (i == 0)
            table = ((0, 0), (2, 1), (2 if first else 0, 1))
            layers.append(Layer(v, table))
    return Scan(1, tuple(layers))


def marked_scan(n, allowed):
    layers = []
    for i in range(n):
        # 0 = failed, 1 = no mark yet, 2 = exactly one permitted mark so far.
        table = ((0, 0), (1, 2 if (allowed >> i) & 1 else 0), (2, 0))
        if i == n-1:
            table = tuple(tuple(int(q == 2) for q in row) for row in table)
        layers.append(Layer(i, table))
    return Scan(int(bool(n)), tuple(layers))


if __name__ == "__main__":
    n = 3
    rows = [[n*r+c for c in range(n)] for r in range(n)]
    cols = list(zip(*rows))
    left, right = grid_scan(rows), grid_scan(cols)
    edges = [(p,q) for line in rows + cols for p,q in zip(line,line[1:])]
    assert majority_closed(left) and majority_closed(right) and solve(left,right)
    for pinlist in product((-1,0,1), repeat=n*n):
        pins = {i:x for i,x in enumerate(pinlist) if x != -1}
        direct = not any(pins.get(p) == pins.get(q) == 0 for p,q in edges)
        free = [i for i in range(n*n) if i not in pins]
        word = [pins.get(i, 1) for i in range(n*n)]
        def extends():
            for values in product((0,1), repeat=len(free)):
                for i,v in zip(free, values):
                    word[i] = v
                if left.accepts(word) and right.accepts(word):
                    return True
            return False
        assert direct == extends()
    sets = range(32)
    palette = [marked_scan(5,s) for s in sets]
    words = list(product((0,1), repeat=5))
    for a,b in product(sets, repeat=2):
        assert any(palette[a].accepts(w) and palette[b].accepts(w) for w in words) == bool(a & b)
    print("19683 partial grid assignments and 1024 pairs of subset descriptions verified")
