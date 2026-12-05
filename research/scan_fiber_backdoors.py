"""Semantic strong majority backdoors for two explicit read-once Boolean scans."""
from itertools import product

from check_clock_scans import Layer, Scan
from scan_majority_solver import forbidden, ids, two_sat


def advance(states, table, pin):
    """Project ordered quadruples onto orbits of permutations of the three witnesses."""
    bits = ((0, 0, 0), (1, 1, 1)) if pin else product((0, 1), repeat=3)
    successor = set()
    for a,b,c in bits:
        median = int(a+b+c >= 2)
        for q,r,s,t in states:
            triple = sorted((table[q][a], table[r][b], table[s][c]))
            successor.add((*triple, table[t][median]))
    return frozenset(successor)


def no_violation(states):
    return not any(q and r and s and not t for q,r,s,t in states)


def is_strong(scan, fixed):
    variables = ids(scan)
    if not set(fixed) <= set(variables):
        raise ValueError("fixed coordinate outside the scan")
    states = frozenset({(scan.start,)*4})
    for layer in scan.layers:
        states = advance(states, layer.table, layer.occurrence in fixed)
    return no_violation(states)


def minimum_single(scan):
    """Return one minimum set, with one predecessor per reached subset per layer."""
    ids(scan)
    start = frozenset({(scan.start,)*4})
    costs = {start: 0}
    history = []
    for layer in scan.layers:
        next_costs, parents = {}, {}
        for state, cost in costs.items():
            for pinned in (False, True):
                nxt = advance(state, layer.table, pinned)
                candidate = cost + int(pinned)
                if nxt not in next_costs or candidate < next_costs[nxt]:
                    next_costs[nxt] = candidate
                    parents[nxt] = (state, pinned)
        costs = next_costs
        history.append(parents)
    best = min((s for s in costs if no_violation(s)), key=costs.__getitem__)
    fixed = set()
    for layer, parents in zip(reversed(scan.layers), reversed(history)):
        best, pinned = parents[best]
        if pinned:
            fixed.add(layer.occurrence)
    return frozenset(fixed)


def restrict(scan, pins):
    """Replace a pinned transition by the selected column for both input values."""
    layers = []
    for l in scan.layers:
        if l.occurrence in pins:
            bit = pins[l.occurrence]
            layers.append(Layer(l.occurrence, tuple((row[bit],row[bit]) for row in l.table)))
        else:
            layers.append(l)
    return Scan(scan.start, tuple(layers))


def joint_decide(left, right):
    if ids(left) != ids(right):
        raise ValueError("different variable sets")
    branch = sorted(minimum_single(left) | minimum_single(right))
    for values in product((0,1), repeat=len(branch)):
        pins = dict(zip(branch, values))
        a = forbidden(restrict(left, pins))
        if a is None:
            continue
        b = forbidden(restrict(right, pins))
        if b is not None and two_sat(len(left.layers), a+b):
            return True
    return False


def rare_slice(scan, selectors, side):
    """Add selector bits and a two-bit tag. Defaults are 01 (left) and 10 (right)."""
    if selectors < 1 or side not in ("left","right"):
        raise ValueError("use at least one selector and specify left or right")
    n = len(ids(scan))
    layers = list(scan.layers)
    width = 1 + max(q for row in layers[-1].table for q in row) if layers else scan.start+1
    # The first selector converts the former final state into h = accepted AND all-zero-so-far.
    layers.append(Layer(n, tuple((int(q != 0),0) for q in range(width))))
    for i in range(1,selectors):
        layers.append(Layer(n+i, ((0,0),(1,0))))
    # In state h, the free tag bit must be 1-h; the other is always zero.
    free, fixed = (1,0) if side == "left" else (0,1)
    layers.append(Layer(n+selectors+free, ((0,1),(1,0))))
    layers.append(Layer(n+selectors+fixed, ((0,0),(1,0))))
    return Scan(scan.start,tuple(layers))
