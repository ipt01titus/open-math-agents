"""Check the nine-digit covering argument with integer arithmetic and the supplied policies."""
from fractions import Fraction
from itertools import combinations, permutations
from math import ceil, lcm, prod
import json
from pathlib import Path

GRID_COUNT = 6670903752021072936960
BOUND = {7: (16, 12, 8, 4, 2, 2), 8: (16, 12, 8, 6, 3, 3)}
DIGITS = range(4)  # index 0 denotes one two-colour component


def require(condition, message):
    if not condition:
        raise ValueError(message)


def types_on_nine():
    # A positive entry is a path (including an isolated vertex). A negative
    # entry is a cycle. List each isomorphism type of maximum degree two.
    types = sorted(list(range(1, 10)) + list(range(-9, -2)), key=lambda n: (abs(n), n))

    def extend(start, remaining, chosen):
        if not remaining:
            yield tuple(chosen)
        for i in range(start, len(types)):
            n = types[i]
            if abs(n) <= remaining:
                yield from extend(i, remaining - abs(n), chosen + [n])

    yield from extend(0, 9, [])


def graph_edges(parts):
    edges = set()
    offset = 0
    for part in parts:
        size = abs(part)
        edges.update((offset+i, offset+i+1) for i in range(size-1))
        if part < 0:
            edges.add((offset, offset+size-1))
        offset += size
    return edges


def maximal_types(limit):
    result = set()
    for parts in types_on_nine():
        edges = graph_edges(parts)
        if len(edges) > limit:
            continue
        degree = [sum(v in edge for edge in edges) for v in range(9)]
        can_extend = any(degree[i] < 2 and degree[j] < 2 and (i, j) not in edges
                         for i, j in combinations(range(9), 2))
        if len(edges) == limit or not can_extend:
            result.add(parts)
    return result


def verify_policies():
    rows = json.loads(Path(__file__).with_name('graph_policies.json').read_text())
    seen = {7: set(), 8: set()}
    for budget, raw_parts, denominator, weighted_sets in rows:
        parts = tuple(raw_parts)
        require(parts not in seen[budget], 'duplicate policy')
        seen[budget].add(parts)
        edges = graph_edges(parts)
        require(denominator == 24 and sum(n for _, n in weighted_sets) == 24, 'policy mass')
        for h, n in weighted_sets:
            require(0 <= h < 512 and type(n) is int and n > 0, 'invalid term')
            require(all(not ((h >> a) & (h >> b) & 1) for a,b in edges), 'dependent hole set')
        for clues in range(1, 512):
            k = clues.bit_count()
            if k <= 6:
                mass = sum(n for holes,n in weighted_sets if not (holes & clues))
                require(mass <= BOUND[budget][k-1], 'containment exceeds bound')
    for budget in (7, 8):
        require(seen[budget] == maximal_types(budget), 'missing maximal graph type')
        print('Graph types with edge budget', budget, len(seen[budget]))


def elementary_parameters():
    tr = [sum(1 << (3*r+c) for r,c in enumerate(p)) for p in permutations(range(3))]
    maxima = [max(sum(not (s & h) for h in tr) for s in range(512) if s.bit_count() == k)
              for k in range(7)]
    def partitions(n, count, lo=2):
        if count == 0:
            if n == 0:
                yield ()
            return
        for a in range(lo, n//count + 1):
            for rest in partitions(n-a, count-1, a):
                yield (a,) + rest
    products = [min(prod(x) for x in partitions(9, t)) for t in range(1, 5)]
    require(maxima == [6,4,3,2,2,1,1] and products == [9,14,20,24], 'unexpected parameters')
    return maxima, products


def containment_bound():
    maxima, products = elementary_parameters()
    options = [(t, k) for t in DIGITS for k in range(t+1, 7)]
    counts, eligible, heavy = ([0]*4 for _ in range(3))
    records = {}

    def add(product):
        # A policy picks pivot class t and final normal class u. Another
        # policy chooses an ordered pair uniformly among the 8*7 digits.
        key = tuple(counts)
        if key not in records:
            choices = []
            for t in DIGITS:
                for u in DIGITS:
                    partners = counts[u] - (t == u)
                    if counts[t] and partners > 0:
                        den = 4*counts[t]*products[t]*maxima[t+1]*partners
                        choices.append((t, u, partners, den, counts[t]*partners))
            common = lcm(*(den for _, _, _, den, _ in choices))
            terms = [(t, u, partners, common//den, multiplicity)
                     for t,u,partners,den,multiplicity in choices]
            records[key] = (terms, common, [0]*(len(terms)+1))
        terms, common, worst = records[key]
        mixed = 0
        for index, (t,u,partners,scale,multiplicity) in enumerate(terms):
            n_heavy = heavy[u] - (t == u == 3)
            factor = 4*partners - (1 if t < 2 else 2)*n_heavy
            v = product*eligible[t]*factor*scale
            worst[index] = max(worst[index], v)
            mixed += v*multiplicity
        worst[-1] = max(worst[-1], mixed)

    def visit(i, start, clue_total, product):
        if i == 8:
            if clue_total >= 17:
                add(product)
            return
        for z in range(start, len(options)):
            t, k = options[z]
            counts[t] += 1
            eligible[t] += (k == t+1)
            heavy[t] += (k >= 4)
            visit(i+1, z, clue_total+k, product*maxima[k])
            counts[t] -= 1
            eligible[t] -= (k == t+1)
            heavy[t] -= (k >= 4)

    visit(0, 0, 0, 1)
    result = Fraction()
    for terms, common, worst in records.values():
        single = Fraction(min(worst[:-1]), common*6**7)
        mixed = Fraction(worst[-1], 56*common*6**7)
        result = max(result, min(single, mixed))
    return result


if __name__ == '__main__':
    verify_policies()
    p = containment_bound()
    require(p == Fraction(125, 275562), 'unexpected covering fraction')
    per_digit = ceil(1/p)
    per_grid = 9*per_digit
    print('Maximum containment probability', p)
    print('Minimal puzzles per omitted digit, at least', per_digit)
    print('Minimal puzzles per grid, at least', per_grid)
    print('Minimal labelled puzzles in total, at least', per_grid*GRID_COUNT)
