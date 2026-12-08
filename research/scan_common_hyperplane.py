"""Deterministic search in a common affine hyperplane for two quarter-density scans.

The scans can have different orders and layer widths. They start and accept in state zero.
Coordinates must be permutations of 0,...,m-1. No truth table is built.
"""


from scan_marginal_deficit import same_residual
from scan_permutation_text import runs


def _insert(basis, vector):
    while vector:
        pivot = vector.bit_length() - 1
        if pivot not in basis:
            basis[pivot] = vector
            break
        vector ^= basis[pivot]


def _affine_rows(rows):
    m = len(rows)
    tag = 1 << m
    layer = {0: {m: tag}}
    for i, cols in rows:
        following = {}
        for q, basis in layer.items():
            for bit, col in enumerate(cols):
                target = following.setdefault(col[q], {})
                for vector in basis.values():
                    append = (1 << i) if bit and vector & tag else 0
                    _insert(target, vector ^ append)
        layer = following
    return layer.get(0, {}).values()


def common_plane(a, b):
    """Return (nonzero coordinate mask, right-hand bit) or None."""
    m = len(a)
    if m == 0 or sorted(i for i, _ in a) != list(range(m)) or sorted(
            i for i, _ in b) != list(range(m)):
        raise ValueError("expected two permutations of the same nonempty coordinates")
    basis = {}
    for rows in (a, b):
        for vector in _affine_rows(rows):
            _insert(basis, vector)
    for free in range(m + 1):
        if free in basis:
            continue
        normal = 1 << free
        for pivot in sorted(basis):
            if bin(normal & basis[pivot]).count("1") % 2:
                normal |= 1 << pivot
        mask = normal & ((1 << m) - 1)
        if mask:
            return mask, normal >> m
    return None


def plane_part(rows, plane, complement):
    """Build H, or H minus the scanner language, in the scanner's own read order."""
    mask, right = plane
    out = []
    for depth, (i, cols) in enumerate(rows):
        def step(q, bit):
            old, p = divmod(q, 2)
            nxt = cols[bit][old]
            p ^= bit & (mask >> i)
            if depth + 1 == len(rows):
                return int(p != right or (complement and nxt == 0))
            return 2 * nxt + p
        out.append((i, tuple(tuple(step(q, bit) for q in range(2 * len(cols[bit])))
                             for bit in (0, 1))))
    return out


def same_language(a, b):
    """Compare explicit deterministic read-once scanners, including different orders."""
    reps = {0: 0}
    pins = 0
    for i, cols in a:
        pins |= 1 << i
        following = {}
        for q, x in reps.items():
            for bit, col in enumerate(cols):
                target = col[q]
                y = x | (bit << i)
                if target in following:
                    if not same_residual(b, pins, following[target], y):
                        return False
                else:
                    following[target] = y
        reps = following
    return all((q == 0) == runs(b, x) for q, x in reps.items())


def _pinned(rows, mask, word):
    return [(i, (cols[(word >> i) & 1],) * 2 if mask & (1 << i) else cols) for i, cols in rows]


def _count(rows, mask, word):
    layer = {0: 1}
    for i, cols in rows:
        following = {}
        choices = ((word >> i) & 1,) if mask & (1 << i) else (0, 1)
        for q, count in layer.items():
            for bit in choices:
                target = cols[bit][q]
                following[target] = following.get(target, 0) + count
        layer = following
    return layer.get(0, 0)


def plane_witness(a, b):
    """Return a common word or None. Raise ValueError when the theorem's promises fail."""
    plane = common_plane(a, b)
    if plane is None:
        raise ValueError("the union has full affine hull")
    half = plane_part(a, plane, False)
    remainder = plane_part(a, plane, True)
    m = len(a)
    if any(4 * _count(rows, 0, 0) != 1 << m for rows in (a, b)):
        raise ValueError("both scans must have quarter density")
    if same_language(b, remainder):
        return None
    pins = word = 0
    for i in range(m):
        pins |= 1 << i
        options = (word, word | (1 << i))
        excess = [_count(a, pins, x) + _count(b, pins, x) - _count(half, pins, x)
                  for x in options]
        if max(excess) > 0:
            word = options[excess.index(max(excess))]
        else:
            # Both child excesses vanish. The parent contains a collision, so at
            # least one child differs from the partition B = H minus A.
            assert excess == [0, 0]
            if same_language(_pinned(b, pins, word), _pinned(remainder, pins, word)):
                word = options[1]
    return word
