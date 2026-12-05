"""Reproduce the finite checks accompanying PNPSATFeedback.lean (standard library).

The matching learner sees only the variable count, label count and rejection
indices. Exhaustive model enumeration is used separately for independent tests.
"""
from functools import lru_cache
from itertools import permutations, product


def literal_universe(n):
    return frozenset(product(range(n), (False, True)))


def clause_holds(clause, word):
    return any(word[variable] == sign for variable, sign in clause)


def rejects(formula, word):
    return [i for i, clause in enumerate(formula) if not clause_holds(clause, word)]


def models(formula, n):
    return [word for word in product((False, True), repeat=n) if not rejects(formula, word)]


def distinct_proposal(rows, n):
    """Match labels to distinct variables by augmenting paths, then choose signs."""
    adjacency = [sorted({variable for variable, _ in row}) for row in rows]
    owner = {}

    def augment(label, visited):
        for variable in adjacency[label]:
            if variable in visited:
                continue
            visited.add(variable)
            if variable not in owner or augment(owner[variable], visited):
                owner[variable] = label
                return True
        return False

    for label in range(len(rows)):
        if not augment(label, set()):
            return None
    word = [False] * n
    for variable, label in owner.items():
        word[variable] = (variable, True) in rows[label]
    return tuple(word)


def refine(rows, label, word):
    """Only literals false on this proposal can belong to the rejected row."""
    changed = frozenset((v, b) for v, b in rows[label] if word[v] != b)
    return rows[:label] + (changed,) + rows[label+1:]


def matching_learner(n, m, feedback):
    """Promise: every hidden label fixes a distinct variable."""
    rows = (literal_universe(n),) * m
    for _ in range(m*n + 1):
        word = distinct_proposal(rows, n)
        if word is None:
            raise ValueError("the transcript admits no variable-saturating matching")
        index = feedback(word)
        if index is None:
            return word
        rows = refine(rows, index, word)
    raise ValueError("feedback exceeded the bound for distinct hidden variables")


def copied_formula(formula, n):
    layers = len(formula) + 1
    original = [frozenset(((j+1)*n+v, b) for v, b in row)
                for j, row in enumerate(formula)]
    links = [frozenset(((j*n+v, False), (((j+1) % layers)*n+v, True)))
             for j in range(layers) for v in range(n)]
    return tuple(original + links), layers*n


def check_copies(formula, n):
    expanded, size = copied_formula(formula, n)
    source_models = models(formula, n)
    expected = {a*(len(formula)+1) for a in source_models}
    assert set(models(expanded, size)) == expected
    for literal in literal_universe(size):
        assert sum(literal in row for row in expanded) <= 2
    for word in source_models:
        layers = len(formula) + 1
        chosen = [next(((j+1)*n+v, b) for v, b in row if word[v] == b)
                  for j, row in enumerate(formula)]
        for j in range(layers):
            for v, bit in enumerate(word):
                layer = (j+1) % layers if bit else j
                chosen.append((layer*n+v, bit))
        assert all(literal in row for literal, row in zip(chosen, expanded))
        assert all((word*layers)[v] == b for v, b in chosen)
        assert all(sum(v == u for u, _ in chosen) <= 2 for v in range(size))
    return bool(source_models)


def check_all_paths(formula, n):
    """Enumerate all consistent proposals and all legal rejection choices."""
    truth = models(formula, n)

    def remaining(rows):
        return sum(max(0, min(len(row), n+1) - len(clause))
                   for row, clause in zip(rows, formula))

    @lru_cache(None)
    def visit(rows):
        proposals = models(rows, n)
        if not proposals:
            assert not truth
        worst = 0
        for word in proposals:
            bad = rejects(formula, word)
            if not bad:
                assert word in truth
            for index in bad:
                updated = refine(rows, index, word)
                assert all(clause <= row for clause, row in zip(formula, updated))
                assert remaining(updated) < remaining(rows)
                worst = max(worst, 1 + visit(updated))
        return worst

    start = (literal_universe(n),) * len(formula)
    worst = visit(start)
    assert worst <= remaining(start)
    return visit.cache_info().currsize, worst


def check_matchings():
    runs = 0
    for n in range(5):
        for m in range(n+1):
            for variables in permutations(range(n), m):
                for signs in product((False, True), repeat=m):
                    units = tuple(zip(variables, signs))
                    def bad_indices(word):
                        return [i for i, (v, b) in enumerate(units) if word[v] != b]
                    for choose in (min, max):
                        result = matching_learner(n, m, lambda word: choose(bad_indices(word), default=None))
                        assert not bad_indices(result)
                        runs += 1
    return runs


if __name__ == "__main__":
    n = 2
    literals = sorted(literal_universe(n))
    all_rows = [frozenset(l for j, l in enumerate(literals) if mask & (1 << j))
                for mask in range(1 << len(literals))]
    count = satisfiable = total_states = max_depth = 0
    for formula in product(all_rows, repeat=2):
        satisfiable += check_copies(formula, n)
        states, depth = check_all_paths(formula, n)
        total_states += states
        max_depth = max(max_depth, depth)
        count += 1
    assert (count, satisfiable, total_states, max_depth) == (256, 221, 1424, 4)
    for n in (0, 1, 3):
        for formula in ((), (frozenset(),), (literal_universe(n),)):
            check_copies(formula, n)
            check_all_paths(formula, n)
    print(f"{count} CNFs, {satisfiable} SAT, {total_states} reachable states, {max_depth} maximum rejections")
    print(f"{check_matchings()} matching learner runs passed")
