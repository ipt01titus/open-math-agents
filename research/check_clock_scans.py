"""Reproduce the two width-three scans and cross-check against direct CNF evaluation."""
from dataclasses import dataclass
from itertools import product


@dataclass(frozen=True)
class Layer:
    occurrence: int
    # table[state][input bit]; state zero is the absorbing rejection state
    table: tuple


@dataclass(frozen=True)
class Scan:
    start: int
    layers: tuple

    def accepts(self, word):
        state = self.start
        for layer in self.layers:
            state = layer.table[state][word[layer.occurrence]]
        return state != 0


def layer(occurrence, transition):
    return Layer(occurrence, tuple(tuple(transition(q, b) for b in (0, 1))
                                   for q in range(3)))


def compile_scans(cnf):
    """Literal +/-v names variable v>=1. Every occurrence has its own input bit."""
    clause_layers = []
    by_variable = {}
    for clause in cnf:
        for index, literal in enumerate(clause):
            if literal == 0:
                raise ValueError("literal zero has no variable")
            identifier = len(clause_layers)
            by_variable.setdefault(abs(literal), []).append(identifier)
            last = index == len(clause) - 1
            sign = int(literal > 0)

            def clause_step(q, b):
                if q == 0:
                    return 0
                satisfied = q == 2 or b == sign
                if last:
                    return int(satisfied)
                return 2 if satisfied else 1

            clause_layers.append(layer(identifier, clause_step))

    equality_layers = []
    for group in by_variable.values():
        for index, identifier in enumerate(group):
            first = index == 0
            last = index == len(group) - 1

            def group_step(q, b):
                if q == 0 or (not first and b != q - 1):
                    return 0
                return 1 if last else b + 1

            equality_layers.append(layer(identifier, group_step))

    return Scan(int(all(cnf)), tuple(clause_layers)), Scan(1, tuple(equality_layers))


def synchronized_nonempty(left, right):
    """Decide intersection for two scans that read all the bits in the same order."""
    if [l.occurrence for l in left.layers] != [r.occurrence for r in right.layers]:
        raise ValueError("incompatible reading orders")
    pairs = {(left.start, right.start)}
    for l, r in zip(left.layers, right.layers):
        pairs = {(l.table[p][bit], r.table[q][bit])
                 for p, q in pairs for bit in (0, 1)}
    return any(p and q for p, q in pairs)


def check(cnf):
    left, right = compile_scans(cnf)
    occurrences = [abs(lit) for c in cnf for lit in c]
    m = len(occurrences)
    assert sorted(l.occurrence for l in right.layers) == list(range(m))
    variables = sorted(set(occurrences))
    true_words = 0
    for word in product((0, 1), repeat=m):
        assignment = dict(zip(occurrences, word))
        consistent = all(assignment[v] == b for v, b in zip(occurrences, word))
        assert right.accepts(word) == consistent
        pos = 0
        satisfied = True
        for clause in cnf:
            satisfied &= any(word[pos+i] == (lit > 0) for i, lit in enumerate(clause))
            pos += len(clause)
        assert left.accepts(word) == satisfied
        true_words += int(consistent and satisfied)
    model_count = 0
    for values in product((0, 1), repeat=len(variables)):
        assignment = dict(zip(variables, values))
        model_count += all(any(assignment[abs(lit)] == (lit > 0) for lit in clause)
                           for clause in cnf)
    assert true_words == model_count
    if tuple(l.occurrence for l in right.layers) == tuple(range(m)):
        assert synchronized_nonempty(left, right) == bool(model_count)
    return 2 ** m


if __name__ == "__main__":
    # All ordered CNFs with at most two clauses of length up to two, including repetitions.
    clauses = [c for n in range(3) for c in product((-2, -1, 1, 2), repeat=n)]
    cases = [cs for k in range(3) for cs in product(clauses, repeat=k)]
    # Include longer clauses, alternating orders, and four-variable examples.
    cases.extend([((1, -2, 1), (2, -1, 3), (-3,)), ((1, 2, 3), (-3, -2, -1)),
                  ((1, 2), (-1, 3), (-2, -3), (4,)), ((1,), (-1,), (1, -1))])
    words = sum(check(c) for c in cases)
    print(f"{len(cases)} CNFs and {words} occurrence words verified")
