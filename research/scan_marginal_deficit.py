"""Find a common word of two width-three ordered scans; rows use the project's format.

Each row is (physical coordinate, (zero-column, one-column)). State zero starts
and accepts. Every physical coordinate occurs once per scan. Pins use integer masks.
"""

from scan_period_interface import Flat, echelon, intersect, periods, validate


def marginal(rows, mask=0, value=0):
    width = len(rows[0][1][0]) if rows else 1
    counts = [1] + [0] * (width - 1)
    for i, columns in rows:
        choices = [(value >> i) & 1] if mask & (1 << i) else (0, 1)
        after = [0] * width
        for bit in choices:
            for q, target in enumerate(columns[bit]):
                after[target] += counts[q]
        counts = after
    return counts[0]


def same_residual(rows, mask, left, right):
    """Test equality for two different assignments to the same pinned coordinates."""
    pairs = {(0, 0)}
    for i, columns in rows:
        choices = [((left >> i) & 1, (right >> i) & 1)] if mask & (1 << i) else [(0, 0), (1, 1)]
        pairs = {(columns[a][p], columns[b][q]) for p, q in pairs for a, b in choices}
    return all((p == 0) == (q == 0) for p, q in pairs)


def complementary(first, second, mask, value):
    """On this subcube, is the second scan the complement of the first?"""
    representatives = {0: value}
    for i, columns in first:
        flag = 1 << i
        choices = [(value >> i) & 1] if mask & flag else (0, 1)
        mask |= flag
        after = {}
        for q, prefix in representatives.items():
            for bit in choices:
                target = columns[bit][q]
                candidate = (prefix & ~flag) | (bit << i)
                if target not in after:
                    after[target] = candidate
                elif not same_residual(second, mask, candidate, after[target]):
                    return False
        representatives = after
    return all((q == 0) != bool(marginal(second, mask, prefix))
               for q, prefix in representatives.items())


def defects(a, b, pinned=0):
    """Polynomial-delay enumeration on the slice with the pinned coordinates zero."""
    free = [i for i in range(len(a)) if not pinned & (1 << i)]
    stack = [(0, pinned, 0)]
    while stack:
        depth, mask, value = stack.pop()
        if complementary(a, b, mask, value):
            continue
        if depth == len(free):
            yield value
        else:
            flag = 1 << free[depth]
            stack.append((depth + 1, mask | flag, value | flag))
            stack.append((depth + 1, mask | flag, value))


def excess_witness(a, b, holes, pinned):
    """Mass |A|+|B|+|listed holes| exceeds the ambient slice size."""
    free = [i for i in range(len(a)) if not pinned & (1 << i)]
    mask = pinned
    value = 0
    for depth, i in enumerate(free, 1):
        mask |= 1 << i
        zeros = [h for h in holes if not h & (1 << i)]
        if marginal(a, mask, value) + marginal(b, mask, value) + len(zeros) > 1 << (len(free)-depth):
            holes = zeros
        else:
            holes = [h for h in holes if h & (1 << i)]
            value |= 1 << i
    return value


def common_word(a, b, use_periods=True):
    """Return a common word or None. Period preprocessing is optional."""
    if len(a) != len(b):
        raise ValueError("different word lengths")
    validate(a)
    validate(b)
    m = len(a)
    deficit = (1 << m) - marginal(a) - marginal(b)
    if deficit < 0:
        return excess_witness(a, b, [], 0)
    pinned = 0
    if use_periods and deficit > 0:
        common = intersect(Flat(0, periods(a)), Flat(0, periods(b)))
        pivots = echelon(common.basis)
        pinned = sum(1 << i for i in pivots)
        deficit, remainder = divmod(deficit, 1 << len(pivots))
        assert remainder == 0
    holes = []
    for word in defects(a, b, pinned):
        if marginal(a, (1 << m)-1, word):
            return word
        holes.append(word)
        if len(holes) > deficit:
            return excess_witness(a, b, holes, pinned)
    return None


def tail_row(i, rule):
    """Transition into two canonical truth states; q=0 means true."""
    return (i, tuple(tuple(0 if rule(q == 0, bit) else 1 for q in range(3)) for bit in (0, 1)))


def gate(rows):
    return list(rows) + [tail_row(len(rows), lambda old, bit: old and not bit)]


def balanced(rows):
    return list(rows) + [tail_row(len(rows), lambda old, bit: old != bool(bit))]


def pad(rows, k, first):
    """All-zero pad preserves the scan; every other pad selects exactly one side."""
    if k < 1:
        raise ValueError("positive padding length required")
    result = list(rows)
    for j in range(k):
        on_one = first if j == k-1 else not first
        result.append(tail_row(len(result), lambda old, bit: on_one if bit else old))
    return result
