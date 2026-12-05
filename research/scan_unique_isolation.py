"""Compile a CNF plus binary affine hash equations directly to two three-state scans."""

from scan_permutation_text import serialized


def compile_isolated(n, clauses, hash_rows):
    """Return tables and coordinate-to-variable labels. A hash row is (mask, target bit).

    Variables are numbered 1 through n. All assignments, even to unused variables,
    are counted. There is exactly one joint word per surviving assignment.
    """
    if n < 1:
        raise ValueError("use at least one source variable")
    first = []
    by_variable = [[] for _ in range(n)]
    labels = []

    def block(literals, parity, target):
        for i, literal in enumerate(literals):
            if literal == 0 or abs(literal) > n:
                raise ValueError("literal outside the declared range")
            coordinate = len(first)
            labels.append(abs(literal) - 1)
            by_variable[abs(literal) - 1].append(coordinate)
            last = i + 1 == len(literals)
            cols = []
            for bit in (0, 1):
                hit = bit ^ (literal < 0)
                column = []
                for state in (0, 1):
                    flag = state ^ hit if parity else state | hit
                    column.append((0 if flag == target else 2) if last else flag)
                cols.append(tuple(column + [2]))
            first.append((coordinate, tuple(cols)))

    for clause in clauses:
        if clause:
            block(clause, False, 1)
        else:
            block((1,), False, 1)
            block((-1,), False, 1)
    for mask, target in hash_rows:
        if not 0 <= mask < 1 << n or target not in (0, 1):
            raise ValueError("bad affine row")
        variables = [i + 1 for i in range(n) if mask & (1 << i)]
        block(variables or (1, 1), True, target)
    for i, group in enumerate(by_variable):
        if not group:
            block((i + 1, -(i + 1)), False, 1)

    second = []
    for group in by_variable:
        for i, coordinate in enumerate(group):
            first_in_group = i == 0
            last = i + 1 == len(group)
            cols = []
            for bit in (0, 1):
                col = []
                for state in (0, 1):
                    if first_in_group or state == bit:
                        col.append(0 if last else bit)
                    else:
                        col.append(2)
                cols.append(tuple(col + [2]))
            second.append((coordinate, tuple(cols)))
    return (first, second), labels


def isolation_round(n, clauses, rng):
    """One randomized Turing-reduction round yielding n+1 oracle descriptions."""
    for k in range(1, n + 2):
        rows = [(rng.getrandbits(n), rng.getrandbits(1)) for _ in range(k)]
        tables, _ = compile_isolated(n, clauses, rows)
        yield serialized(tables)


def blind_counterexample(n, filters):
    """Build a CNF with a nonempty solution set meeting each given filter evenly.

    filters[j](x) is membership on the n-bit integer x. The method inspects only
    the first t+1 points for t filters. It returns a solution mask and a CNF.
    """
    t = len(filters)
    if n < 1 or t >= 1 << n:
        raise ValueError("the number of tests must be smaller than the domain")
    basis = {}
    support = 0
    for point in range(t + 1):
        col = sum(int(bool(test(point))) << j for j, test in enumerate(filters))
        combination = 1 << point
        while col:
            pivot = col.bit_length() - 1
            if pivot not in basis:
                basis[pivot] = col, combination
                break
            other, sources = basis[pivot]
            col ^= other
            combination ^= sources
        if not col:
            support = combination
            break
    assert support
    low = t.bit_length()
    cnf = [(-i,) for i in range(low + 1, n + 1)]
    for x in range(1 << low):
        if not support & (1 << x):
            cnf.append(tuple(-i if x & (1 << (i - 1)) else i for i in range(1, low + 1)))
    return support, cnf
