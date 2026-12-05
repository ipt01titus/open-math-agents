"""Simultaneous Boolean quadratic equations for two explicit three-state scans.

A polynomial is a set of monomials with coefficient one. A monomial is a
bit mask; mask zero denotes the constant one. Equations have right side zero.
"""

from itertools import combinations


def parity(bits):
    return bin(bits).count("1") % 2


def directions(mask):
    while mask:
        pivot = mask & -mask
        yield pivot
        mask ^= pivot


def combine(basis, mask):
    out = 0
    for bit in directions(mask):
        out ^= basis[bit.bit_length() - 1]
    return out


def evaluate(poly, point):
    return sum(point & term == term for term in poly) % 2


def affine_space(dim, equations):
    """Solve parities of (mask & point) = rhs. Return origin and kernel basis."""
    pivots = {}
    for mask, rhs in equations:
        while mask:
            lead = mask.bit_length() - 1
            if lead not in pivots:
                pivots[lead] = mask, rhs
                break
            row, value = pivots[lead]
            mask ^= row
            rhs ^= value
        if not mask and rhs:
            return None

    def fill(point, homogeneous):
        for i in sorted(pivots):
            mask, rhs = pivots[i]
            if parity(mask & point) ^ (0 if homogeneous else rhs):
                point |= 1 << i
        return point

    return fill(0, False), [fill(1 << i, True) for i in range(dim) if i not in pivots]


def scale_bit(poly, bit):
    out = set()
    for monomial in poly:
        out ^= {monomial | bit}
    return out


def interpolate(values, left, right):
    out = {0} if values[0] else set()
    if values[1] != values[0]:
        out ^= left
    if values[2] != values[0]:
        out ^= right
    return out


def encode(scans):
    """A scan is (initial state, accepting states, [(coordinate, columns), ...])."""
    if len(scans) != 2:
        raise ValueError("two scans required")
    m = len(scans[0][2])
    polys = []
    next_bit = m
    for initial, accepting, rows in scans:
        if sorted(coord for coord, _ in rows) != list(range(m)):
            raise ValueError("orders must permute the same coordinates")
        if initial not in range(3) or not set(accepting).issubset(range(3)):
            raise ValueError("invalid initial or terminal state")
        state = [{0} if initial == s else set() for s in (1, 2)]
        for coord, cols in rows:
            if len(cols) != 2 or any(
                len(c) != 3 or any(s not in range(3) for s in c) for c in cols
            ):
                raise ValueError("expected two maps on three states")
            output = []
            for target in (1, 2):
                zero, one = [
                    interpolate([s == target for s in col], *state) for col in cols
                ]
                new_bit = {1 << next_bit}
                next_bit += 1
                polys.append(new_bit ^ zero ^ scale_bit(zero ^ one, 1 << coord))
                output.append(new_bit)
            state = output
        polys.append({0} ^ interpolate([s in accepting for s in range(3)], *state))
    return m, next_bit, polys


def pullback(poly, origin, basis):
    """Coefficients after an affine substitution, by first and second differences."""
    value = evaluate(poly, origin)
    out = {0} if value else set()
    first = [evaluate(poly, origin ^ u) for u in basis]
    for i, bit in enumerate(first):
        if value ^ bit:
            out.add(1 << i)
    for i, j in combinations(range(len(basis)), 2):
        if value ^ first[i] ^ first[j] ^ evaluate(poly, origin ^ basis[i] ^ basis[j]):
            out.add((1 << i) | (1 << j))
    return out


def linear_consequences(polys):
    """Eliminate quadratic monomials and retain a row-equivalent system."""
    pivot_rows = {}
    equations = []
    for row in polys:
        row = set(row)
        while True:
            lead = max((t for t in row if t & (t - 1)), default=0)
            if not lead:
                mask = sum(t for t in row if t)
                equations.append((mask, int(0 in row)))
                break
            if lead not in pivot_rows:
                pivot_rows[lead] = row
                break
            row ^= pivot_rows[lead]
    return list(pivot_rows.values()), equations


def reduce_system(dim, polys):
    offset = 0
    lift = [1 << i for i in range(dim)]
    while True:
        polys, linear = linear_consequences(polys)
        solution = affine_space(dim, linear)
        if solution is None:
            return None
        origin, basis = solution
        if len(basis) == dim:
            return polys, offset, lift
        polys = [pullback(p, origin, basis) for p in polys]
        offset ^= combine(lift, origin)
        lift = [combine(lift, u) for u in basis]
        dim = len(basis)


def orthogonal_mask(poly, v):
    """Coefficient mask for w -> B(v,w), the polar form of poly."""
    mask = 0
    for pair in poly:
        if pair & (pair - 1):
            a = pair & -pair
            b = pair ^ a
            if v & a:
                mask ^= b
            if v & b:
                mask ^= a
    return mask


def extend(span, candidates):
    pivots = {}
    added = []
    for group, vectors in enumerate((span, candidates)):
        for v in vectors:
            row = v
            while row:
                lead = row.bit_length() - 1
                if lead not in pivots:
                    pivots[lead] = row
                    if group:
                        added.append(v)
                    break
                row ^= pivots[lead]
    return added


def isotropic(dim, polys, seed):
    """Extend a common isotropic seed to an inclusion-maximal common subspace."""
    U = list(seed)
    constraints = [orthogonal_mask(p, u) for u in U for p in polys]
    while True:
        _, allowed = affine_space(dim, ((w, 0) for w in constraints))
        extra = extend(U, allowed)
        if not extra:
            return U
        u = extra[0]
        U.append(u)
        constraints.extend(orthogonal_mask(p, u) for p in polys)


def solve(scans):
    """Return (word or None, codimension or None, number of affine cosets tested)."""
    m, dim, polys = encode(scans)
    reduced = reduce_system(dim, polys)
    if reduced is None:
        return None, None, 0
    polys, offset, lift = reduced
    dim = len(lift)
    rows = (sum((1 << i) for i, v in enumerate(lift) if v & (1 << j)) for j in range(m))
    _, fixed_word = affine_space(dim, ((mask, 0) for mask in rows))
    U = max((isotropic(dim, polys, fixed_word), isotropic(dim, polys, [])), key=len)
    complement = extend(U, [1 << i for i in range(dim)])
    for choice in range(1 << len(complement)):
        origin = combine(complement, choice)
        equations = []
        for p in polys:
            value = evaluate(p, origin)
            coeffs = sum(
                1 << i for i, u in enumerate(U) if evaluate(p, origin ^ u) != value
            )
            equations.append((coeffs, value))
        inside = affine_space(len(U), equations)
        if inside is not None:
            point = offset ^ combine(lift, origin ^ combine(U, inside[0]))
            return (
                tuple((point >> j) & 1 for j in range(m)),
                len(complement),
                choice + 1,
            )
    return None, len(complement), 1 << len(complement)
