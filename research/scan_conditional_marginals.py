"""Width-three scans with fixed marginal counts on every sufficiently large subcube.

Each scan starts and accepts in state 0. Rows are (physical coordinate,
(zero transition column, one transition column)), as in scan_unique_isolation.
"""

def parity_rows(coordinates, begin, finish):
    """Accumulate one parity in states 0/1. State 2 carries an absorbing outcome."""
    rows = []
    for index, coordinate in enumerate(coordinates):
        columns = []
        for bit in (0, 1):
            column = []
            for q in range(3):
                state = begin[q] if index == 0 else q
                state = state ^ bit if state < 2 else 2
                column.append(finish[state] if index + 1 == len(coordinates) else state)
            columns.append(tuple(column))
        rows.append((coordinate, tuple(columns)))
    return rows


def mask_pair(first, second, length):
    """Append two parity selectors. Each side accepts one quarter for every core word."""
    if len(first) != len(second) or length < 1:
        raise ValueError("equal core lengths and positive block length required")
    h = len(first)
    u = range(h, h + length)
    v = range(h + length, h + 2*length)

    def side(core, own, other):
        # Old acceptance wants even own parity, rejection wants odd own parity.
        rows = list(core) + parity_rows(own, (0, 1, 1), (0, 2, 2))
        # Both must satisfy even parity on the other block.
        return rows + parity_rows(other, (0, 2, 2), (0, 1, 1))

    return side(first, u, v), side(second, v, u)


def close_to_half(first, second, length, guards):
    """Parity-encoded overwrite rows preserve separate marginal immunity."""
    if guards < 1:
        raise ValueError("positive number of guard blocks required")
    a,b = mask_pair(first, second, length)
    for j in range(guards):
        block = range(len(a), len(a)+length)
        for rows, on_odd in ((a, j == guards-1), (b, j != guards-1)):
            # When old == on_odd, emit this value regardless of parity (state 2).
            # Otherwise even keeps the old value and odd overwrites it.
            begin = tuple(2 if (q == 0) == on_odd else 0 for q in range(3))
            same, opposite = (0, 1) if on_odd else (1, 0)
            rows.extend(parity_rows(block, begin, (opposite, same, same)))
    return a,b


def middle_template(order, left_phase, right_phase):
    """The two adjacent parity checks in odd read order."""
    r = len(order)//2
    if len(order) != 2*r+1 or not r:
        raise ValueError("odd length at least three required")
    rows = parity_rows(order[:r], (0, 0, 0), (0, 1, 2))
    columns = []
    for center in (0, 1):
        columns.append(tuple(center ^ right_phase if (q ^ left_phase) == center else 2
                             for q in range(3)))
    rows.append((order[r],tuple(columns)))
    return rows + parity_rows(order[r+1:], (0, 1, 2), (0, 1, 1))


def same_order_equal(a, b):
    pairs = {(0, 0)}
    for (i, ac), (j, bc) in zip(a, b):
        if i != j:
            raise ValueError("different orders")
        pairs = {(ac[z][p], bc[z][q]) for p,q in pairs for z in (0,1)}
    return len(a) == len(b) and all((p == 0) == (q == 0) for p,q in pairs)


def extreme_equations(scan):
    """Recognize quarter-density scans of maximum immunity on odd length."""
    from scan_period_interface import validate
    if validate(scan) > 3:
        raise ValueError("expected width at most three")
    m = len(scan)
    if m < 3 or m % 2 == 0:
        raise ValueError("expected an odd number of bits at least three")
    order = [i for i,_ in scan]
    mid = m//2
    for a in (0,1):
        for b in (0,1):
            if same_order_equal(scan, middle_template(order,a,b)):
                return [(sum(1 << i for i in order[:mid+1]), a),
                        (sum(1 << i for i in order[mid:]), b)]
    return None


def extreme_intersection(a,b):
    """Return (count, witness or None), or reject a pair outside the class."""
    from scan_quadratic_joint import affine_space
    if len(a) != len(b):
        raise ValueError("different lengths")
    eq_a, eq_b = extreme_equations(a), extreme_equations(b)
    if eq_a is None or eq_b is None:
        raise ValueError("outside the extremal quarter-density class")
    values = affine_space(len(a), eq_a + eq_b)
    if values is None:
        return 0, None
    word, basis = values
    return 1 << len(basis), word


def nonlinear_one_below(ell):
    """Quarter density and immunity exactly ell-1 on 2*ell+1 bits."""
    if ell < 2:
        raise ValueError("ell must be at least two")
    z = ell - 1
    rows = parity_rows(range(z), (0,0,0), (0,1,2))
    # Compare the incoming parity to z1. Keep z1 on success.
    rows.append((z, ((0,2,2),(2,1,2))))
    rows.append((z+1, ((0,1,2),(1,1,2))))  # OR z2 on live states
    rows.append((z+2, ((0,1,2),(1,0,2))))  # XOR z3 on live states
    return rows + parity_rows(range(z+3,2*ell+1), (0,1,2), (0,1,1))
