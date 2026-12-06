"""Known common subcube with two possible joint period spaces."""

from scan_unique_isolation import compile_isolated


def hidden_period_instance(n, clauses, pad=None):
    """The joint periods are exactly all pad shifts for UNSAT, or just zero for SAT.

    If pad is omitted, the known common subcube has dimension half the raw
    word length. Its free coordinates form a contiguous suffix.
    """
    if n < 1:
        raise ValueError("use at least one declared source variable")
    clauses = [tuple(c) for c in clauses]
    if any(not 1 <= abs(lit) <= n for c in clauses for lit in c):
        raise ValueError("literal outside the source domain")
    t = n + 1
    core = [(-t,) + c for c in clauses] + [(t, -i) for i in range(1, n + 1)]
    h = sum(map(len, core)) + 1
    if pad is None:
        pad = h
    if pad < 1:
        raise ValueError("use a nonempty pad")
    trailer = tuple(range(t, t + pad + 1))
    (left, right), owners = compile_isolated(t + pad, core + [trailer], [])
    # Keep the second scanner's occurrence-equality tests. Replace the first
    # scanner's final clause by the guarded all-zero check. State 2 is failure.
    first = h - 1
    left[first] = (first, ((0, 0, 2), (1, 1, 2)))
    for i in range(h, h + pad):
        last = i + 1 == h + pad
        left[i] = (i, ((0, 0 if last else 1, 2), (0, 2, 2)))
    return (left, right), owners, h


def even_extension(table, raw_size, pad):
    """Read the pad after the old final state; accept exactly a successful even pad."""
    rows = list(table)
    rows.append((raw_size, ((0, 2, 2), (1, 2, 2))))
    for i in range(1, pad):
        rows.append((raw_size + i, ((0, 1, 2), (1, 0, 2))))
    return rows


def visible_period_sat(n, clauses, factor=99):
    """SAT on instances with large, explicitly known periods for both scanners.

    With factor=99 the common period dimension is at least 99% of word length.
    Every individual input bit is essential to both scans.
    """
    if n < 1 or factor < 1:
        raise ValueError("positive variable count and padding factor required")
    cnf = [tuple(c) for c in clauses]
    if any(not 1 <= abs(lit) <= n for c in cnf for lit in c):
        raise ValueError("literal outside the source domain")
    if any(not c for c in cnf):
        cnf = [(1,), (-1,)]
    # Two distinct occurrence coordinates per variable even for unit clauses.
    # A true clause on consistent words remains a real OR test on raw occurrences.
    cnf += [(i, -i) for i in range(1, n + 1)]
    (left, right), owners = compile_isolated(n, cnf, [])
    h = len(owners)
    pad = factor * (h + 1) + 1
    return (even_extension(left, h, pad), even_extension(right, h, pad)), owners, pad
