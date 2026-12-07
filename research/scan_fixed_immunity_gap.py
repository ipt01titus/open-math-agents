"""Disjoint affine partitions for width-three, quarter-density scans.

Rows use physical coordinates and two transition columns. State zero is the
initial and accepting state. Quarter density and correlation immunity
are recognized exactly before the partition is constructed.
"""
from itertools import product

from scan_period_interface import validate
from scan_quadratic_joint import affine_space


def run_from(rows, state, word):
    for coordinate, columns in rows:
        state = columns[(word >> coordinate) & 1][state]
    return state


def suffix_patterns(rows, reached):
    patterns = {1}  # singleton terminal accept state
    for _, columns in reversed(rows):
        patterns = {sum(1 << q for q, dest in enumerate(col) if mask >> dest & 1)
                    for col in columns for mask in patterns}
    return {mask & reached for mask in patterns}


def suffix_parity(rows, state):
    """Recover and check the acceptance bit as phase XOR physical parity."""
    phase = int(run_from(rows, state, 0) == 0)
    mask = sum(1 << i for i, _ in rows if int(run_from(rows, state, 1 << i) == 0) != phase)
    pairs = {(state, phase)}
    for i, cols in rows:
        pairs = {(col[q], bit ^ (b & (mask >> i & 1)))
                 for q, bit in pairs for b, col in enumerate(cols)}
    if any((q == 0) != bool(bit) for q, bit in pairs):
        raise ValueError("complementary suffix did not reduce to parity")
    return mask, phase


def quarter_immunity(scan):
    """Exact order via sums of squared Walsh coefficients, or None for other densities."""
    width = validate(scan)
    if width > 3:
        raise ValueError("expected width at most three")
    polys = {(0, 0): [1]}
    for j, (_, cols) in enumerate(scan):
        updated = {}
        for (p, q), coeff in polys.items():
            for a, col in enumerate(cols):
                for b, other in enumerate(cols):
                    key = col[p], other[q]
                    if key not in updated:
                        updated[key] = [0] * (j + 2)
                    dest = updated[key]
                    sign = 1 if a == b else -1
                    for k, value in enumerate(coeff):
                        dest[k] += value
                        dest[k + 1] += sign * value
        polys = updated
    profile = polys.get((0, 0))
    if not profile or 16 * profile[0] != 4 ** len(scan):
        return None
    return next(k - 1 for k in range(1, len(profile)) if profile[k])


def independent_candidates(candidates):
    """Keep original vectors, ordered by degree; row reduction is only the span test."""
    pivots = {}
    kept = []
    for vec, mask, degree in sorted(candidates, key=lambda item: -item[2]):
        residual = list(vec)
        for i, value in enumerate(residual):
            if not value:
                continue
            if i not in pivots:
                pivots[i] = residual
                kept.append((vec, mask, degree))
                break
            basis = pivots[i]
            residual[:] = [basis[i]*a - value*b for a, b in zip(residual, basis)]
    return kept


def highest_support(prefix, pins, live):
    """A maximum-degree Fourier monomial of full parity times the signed live flag."""
    width = len(prefix[0][1][0])
    candidates = [([1] + [0] * (width - 1), 0, 0)]
    for i, cols in prefix:
        nxt = []
        for vec, mask, degree in candidates:
            images = []
            for col in cols:
                image = [0] * width
                for q, dest in enumerate(col):
                    image[dest] += vec[q]
                images.append(image)
            if i in pins:
                nxt.append((images[pins[i]], mask, degree))
            else:
                a, b = images
                nxt.append(([u - v for u, v in zip(a,b)], mask, degree))
                nxt.append(([u + v for u, v in zip(a,b)], mask | (1 << i), degree + 1))
        candidates = independent_candidates(nxt)
    for vec, mask, degree in candidates:
        if sum(v if q in live else -v for q, v in enumerate(vec)):
            return mask, degree
    raise AssertionError("signed Boolean function has empty Fourier support")


def correction_leaves(prefix, live, d):
    pending = [{}]
    while pending:
        pins = pending.pop()
        mask, degree = highest_support(prefix, pins, live)
        if degree > d:
            raise ValueError("prefix exceeds the correlation-immunity degree bound")
        if degree == 0:
            yield pins
            continue
        coords = [i for i, _ in prefix if mask >> i & 1]
        for bits in product((0, 1), repeat=degree):
            child = pins.copy()
            child.update(zip(coords, bits))
            pending.append(child)


def fold_pins(prefix, pins):
    """Compose forced rows into the start state or preceding free row."""
    start = 0
    rows = []
    for i, cols in prefix:
        if i not in pins:
            rows.append((i, cols))
        elif rows:
            j, prev = rows[-1]
            col = cols[pins[i]]
            rows[-1] = j, tuple(tuple(col[q] for q in side) for side in prev)
        else:
            start = cols[pins[i]][start]
    return start, rows


def anchor_cells(prefix, pins, suffix_checks):
    start, rows = fold_pins(prefix, pins)
    layers = [({start}, set())]
    masks = [0]
    for i, cols in rows:
        prev = layers[-1]
        curr = tuple({cols[b][q] for b in (0, 1) for q in prev[h ^ b]} for h in (0, 1))
        if curr[0] & curr[1]:
            raise ValueError("opposite prefix parities reached the same state")
        layers.append(curr)
        masks.append(masks[-1] | (1 << i))

    # Past the last anchor, visiting any singleton is forbidden. The unique
    # nonsingleton parity, when it exists, fixes every later physical bit.
    fixed = [(1 << i, bit) for i, bit in pins.items()]
    for j, classes in enumerate(layers):
        for h, states in enumerate(classes):
            if len(states) != 1:
                continue
            q = next(iter(states))
            equations = fixed + [(masks[j], h)]
            for r in range(j, len(rows)):
                following = layers[r + 1]
                if max(map(len, following)) < 2:
                    break
                next_h = int(len(following[1]) >= 2)
                bit = h ^ next_h
                i, cols = rows[r]
                equations.append((1 << i, bit))
                q, h = cols[bit][q], next_h
            else:
                if q in suffix_checks:
                    yield equations + [suffix_checks[q]]


def affine_cells(scan, t=None):
    """Return a pairwise-disjoint list of GF(2) equation systems."""
    order = quarter_immunity(scan)
    if order is None or (t is not None and not 0 <= t <= order):
        raise ValueError("quarter density and requested immunity are required")
    if t is None:
        t = order
    width = len(scan[0][1][0])
    m = len(scan)
    n = m - t
    d = n - t - 1
    if width > 3 or t < 0 or n < 2 or d < 0:
        raise ValueError("expected width at most three and 0 <= t < m/2, n >= 2")
    prefix, suffix = scan[:n], scan[n:]
    weights = [1] + [0] * (width - 1)
    for _, cols in prefix:
        updated = [0] * width
        for col in cols:
            for q, dest in enumerate(col):
                updated[dest] += weights[q]
        weights = updated
    reached = sum(1 << q for q, mass in enumerate(weights) if mass)
    patterns = suffix_patterns(suffix, reached)
    if any(sum(mass for q, mass in enumerate(weights) if mask >> q & 1) != 1 << (n - 2)
           for mask in patterns):
        raise ValueError("a fixed suffix does not have quarter density")

    if len(patterns) == 1:
        if n > 3 * d:
            raise ValueError("suffix-independent prefix exceeds the degree bound")
        accepted = next(iter(patterns))
        cells = []
        for bits in product((0, 1), repeat=n):
            q = 0
            cell = []
            for (i, cols), bit in zip(prefix, bits):
                q = cols[bit][q]
                cell.append((1 << i, bit))
            if accepted >> q & 1:
                cells.append(cell)
        return cells

    if len(patterns) != 2 or any(mask & (mask - 1) for mask in patterns):
        raise ValueError("unexpected quarter-cut patterns")
    live = sorted(mask.bit_length() - 1 for mask in patterns)
    parity, phase = suffix_parity(suffix, live[0])
    if not parity:
        raise ValueError("expected both suffix orientations")
    # Being the two singleton masks ensures the other state is complementary.
    checks = {live[0]: (parity, 1 ^ phase), live[1]: (parity, phase)}
    cells = []
    for pins in correction_leaves(prefix, live, d):
        cells.extend(anchor_cells(prefix, pins, checks))
    return cells


def intersection(first, second, t=None):
    """Exact count and an optional common word, even for different read orders."""
    if len(first) != len(second):
        raise ValueError("different scan lengths")
    left, right = affine_cells(first, t), affine_cells(second, t)
    total, witness = 0, None
    for a in left:
        for b in right:
            solution = affine_space(len(first), a + b)
            if solution is not None:
                origin, basis = solution
                total += 1 << len(basis)
                if witness is None:
                    witness = origin
    return total, witness
