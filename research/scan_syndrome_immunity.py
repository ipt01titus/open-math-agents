"""Two quarter-density lifts of explicit width-three, read-once branching programs.

Rows use the existing (physical coordinate, (zero column, one column)) format.
State zero starts the scan and is the only accepting final state.
"""


def _core(rows):
    if not rows or sorted(i for i, _ in rows) != list(range(len(rows))):
        raise ValueError("expected a nonempty permutation of the core coordinates")
    if any(len(cols) != 2 or any(len(col) != 3 or
           any(q not in range(3) for q in col) for col in cols) for _, cols in rows):
        raise ValueError("expected two total transition columns on three states")


def _columns(width, transition):
    return tuple(tuple(transition(q, bit) for q in range(width)) for bit in (0, 1))


def syndrome_lift(rows, length, reject_offset):
    """Embed a scan in width four, with a three-block binary simplex-code tail."""
    _core(rows)
    if length < 1 or reject_offset not in (1, 2):
        raise ValueError("expected positive block length and offset 1 or 2")
    h = len(rows)
    out = [(i, tuple(tuple(col) + (3,) for col in cols)) for i, cols in rows]
    for j in range(3 * length):
        label = 1 + j // length
        def step(q, bit):
            phase = (0 if q == 0 else reject_offset) if j == 0 else q
            return phase ^ (label if bit else 0)
        out.append((h + j, _columns(4, step)))
    return out


def extremal_lift(rows):
    """Encode the scan's acceptance bit in a semilinear quasigroup on h+1 triples."""
    _core(rows)
    out = []
    # State 4*q + p carries the core state and two running parities.
    # Between the first and second physical bit of a triple store the first bit too.
    identity = (tuple(range(3)), tuple(range(3)))
    for coordinate, cols in list(rows) + [(len(rows), identity)]:
        a, b, c = 3 * coordinate, 3 * coordinate + 1, 3 * coordinate + 2
        out.append((a, _columns(12, lambda state, bit: 2 * (state ^ bit) + bit)))
        def read_c(temp, bit):
            state, first = divmod(temp, 2)
            core, parity = divmod(state, 4)
            return 4 * cols[first ^ bit][core] + (parity ^ (3 * bit))
        out.append((c, _columns(24, read_c)))
        def read_b(state, bit):
            core, parity = divmod(state ^ (2 * bit), 4)
            if coordinate == len(rows):
                return int(parity != 2 * int(core == 0))
            return 4 * core + parity
        out.append((b, _columns(12, read_b)))
    return out


def accepted_count(rows):
    """Count one explicit deterministic scan by layerwise propagation."""
    count = [1]
    for _, cols in rows:
        following = [0] * (1 + max(max(col) for col in cols))
        for col in cols:
            for q, mass in enumerate(count):
                following[col[q]] += mass
        count = following
    return count[0]


def recover_intersection(h, accepted_a, accepted_b, extremal_joint):
    """Recover an ordinary intersection count from one exact extremal oracle call."""
    agreement, remainder = divmod(extremal_joint, 1 << (2 * h + 1))
    numerator = agreement + accepted_a + accepted_b - (1 << h)
    if remainder or numerator < 0 or numerator % 2:
        raise ValueError("inconsistent counts")
    return numerator // 2
