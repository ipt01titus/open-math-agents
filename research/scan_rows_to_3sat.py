"""One indexed 3-CNF clause of an arbitrary valid explicit two-scan instance."""


def clause_count(m):
    return 20 * m + 16


def variable_count(m):
    return 7 * m + 6


def clause_at(m, row, starts, finals, clause):
    """Signed DIMACS literals. row(side,i) returns (coordinate, columns[bit][state])."""
    if not 0 <= clause < clause_count(m):
        raise IndexError(clause)
    side, j = divmod(clause, 10 * m + 8)

    def state(i, q):
        return 1 + m + 3 * (side * (m + 1) + i) + q

    if j < 4 * (m + 1):
        layer, k = divmod(j, 4)
        if k == 0:
            return tuple(state(layer, q) for q in range(3))
        q, r = ((0, 1), (0, 2), (1, 2))[k - 1]
        a, b = -state(layer, q), -state(layer, r)
        return a, b, b
    j -= 4 * (m + 1)
    if j < 6 * m:
        layer, k = divmod(j, 6)
        q, b = divmod(k, 2)
        coord, cols = row(side, layer)
        guard = -(1 + coord) if b else 1 + coord
        return -state(layer, q), guard, state(layer + 1, cols[b][q])
    j -= 6 * m
    if not j:
        a = state(0, starts[side])
        return a, a, a
    q = j - 1
    a = state(m, q)
    return (a, -a, a) if q in finals[side] else (-a, -a, -a)
