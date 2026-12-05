"""Finite cross-checks for the Hall-deficiency transfer and the projection barrier.

Run with Python 3.9+ and no dependencies. Variables and literal sets use bit masks.
Signed clauses are (positive mask, negative mask). A set bit in an input means true.
"""
from functools import lru_cache
from itertools import combinations, product


def models(row, word):
    positive, negative = row
    return bool((positive & word) | (negative & ~word))


def names(row):
    return row[0] | row[1]


def hall_deficit(rows):
    neighborhoods = [0]
    best = 0
    for row in rows:
        mask = names(row)
        neighborhoods += [mask | seen for seen in neighborhoods]
    for indices, mask in enumerate(neighborhoods):
        best = max(best, bin(indices).count('1') - bin(mask).count('1'))
    return best


def matching_deficit(rows):
    occupied = {}

    def augment(i, visited):
        pending = names(rows[i])
        while pending:
            bit = pending & -pending
            pending ^= bit
            if bit in visited:
                continue
            visited.add(bit)
            if bit not in occupied or augment(occupied[bit], visited):
                occupied[bit] = i
                return True
        return False

    for index in range(len(rows)):
        augment(index, set())
    return len(rows) - len(occupied)


def ordinary_clauses(n):
    rows = []
    for digits in product(range(3), repeat=n):
        rows.append(tuple(sum(1 << i for i, d in enumerate(digits) if d == sign)
                          for sign in (1, 2)))
    return rows


def projection_cases():
    candidates = ordinary_clauses(3)
    checked = isolated = positive_bound = certificates = 0
    # Two visible bits, one existential bit. Distinct, non-tautological gadget rows.
    for size in range(5):
        for gadget in combinations(candidates, size):
            accepted = {a for a in range(4)
                        if any(all(models(row, a | aux) for row in gadget) for aux in (0, 4))}
            aux = tuple((p & 4, n & 4) for p, n in gadget)
            aux_deficit = matching_deficit(aux)
            assert aux_deficit == hall_deficit(aux)
            for a in accepted:
                blocked = sum((a ^ bit) not in accepted for bit in (1, 2))
                assert aux_deficit >= blocked
                # Every word in the chosen visible subcube must admit the same y.
                costs = [bin(mask).count('1') for mask in range(4) for y in (0, 4)
                         if all(all(models(row, other | y) for row in gadget)
                                for other in range(4) if (a ^ other) & mask == 0)]
                assert min(costs) <= aux_deficit
                certificates += 1
                for extra in ((), ((3, 0),), ((1, 0), (0, 2)), ((3, 0), (3, 0), (3, 0))):
                    all_rows = gadget + extra
                    k = matching_deficit(all_rows)
                    assert k + 2 >= len(extra) + blocked
                    positive_bound += len(extra) + blocked > 2
                    checked += 1
                isolated += blocked == 2
    # Equality encoded by three essential gadget rows. Both auxiliary settings
    # always extend each accepted visible input, so no complete model is isolated.
    equality = ((2 | 4, 1), (2, 1 | 4), (1, 2))
    assert {a for a in range(8) if all(models(row, a) for row in equality)} == {0, 3, 4, 7}
    for size in range(5):
        assert matching_deficit(equality + ((1, 0),) * size) == size
    # A substantive boundary: with fresh auxiliary-only external rows the extra
    # constraints can be matched separately, so the m lower bound fails.
    assert matching_deficit(((2, 1), (1, 2), (4, 0), (8, 0))) == 0
    return checked, isolated, positive_bound, certificates


def feedback_cases():
    # All signed two-variable clauses, including empty and tautological clauses.
    rows = list(product(range(4), repeat=2))
    totals = [0, 0]
    for hidden in product(rows, repeat=2):
        bound = matching_deficit(hidden)
        sat = any(all(models(row, a) for row in hidden) for a in range(4))

        @lru_cache(None)
        def visit(state):
            assert matching_deficit(state) == hall_deficit(state) <= bound
            proposals = [a for a in range(4) if all(models(row, a) for row in state)]
            totals[0] += 1
            if not proposals:
                assert not sat
            for a in proposals:
                for i, row in enumerate(hidden):
                    if models(row, a):
                        continue
                    p, n = state[i]
                    new = (p & ~a, n & a)
                    assert new != state[i]
                    assert row[0] & ~new[0] == row[1] & ~new[1] == 0
                    totals[1] += 1
                    visit(state[:i] + (new,) + state[i+1:])

        visit(((3, 3), (3, 3)))
    return tuple(totals)


def copy_cases():
    # n=m=2. Check both signs, empty clauses, repeated clauses and tautologies.
    n = m = 2
    rows = list(product(range(4), repeat=2))
    formulas = certificates = 0
    for source in product(rows, repeat=m):
        expanded = [(p << ((i+1)*n), q << ((i+1)*n)) for i, (p, q) in enumerate(source)]
        for layer in range(m+1):
            for v in range(n):
                expanded.append((1 << (((layer+1) % (m+1))*n+v), 1 << (layer*n+v)))
        assert matching_deficit(expanded) == hall_deficit(expanded) == m
        formulas += 1
        for word in range(1 << n):
            value = sum(word << (i*n) for i in range(m+1))
            choices = []
            for p, q in expanded:
                true_literals = [(1 << v, 0) for v in range((m+1)*n) if (p & value) >> v & 1]
                true_literals += [(0, 1 << v) for v in range((m+1)*n) if (q & ~value) >> v & 1]
                choices.append(true_literals)
            for selected in product(*choices):
                count = [sum(bool(names(r) & (1 << v)) for r in selected) for v in range((m+1)*n)]
                assert max(count) <= 2 and count.count(2) == m
                assert matching_deficit(selected) == m
                certificates += 1
    return formulas, certificates


if __name__ == '__main__':
    print('projection (inequalities, isolated visible models, positive lower bounds, fixed-witness certificates):', projection_cases())
    print('feedback (states, legal rejections):', feedback_cases())
    print('copy reduction (formulas, chosen certificates):', copy_cases())
