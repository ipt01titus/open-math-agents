"""Reproduce the affine-column classification, witness solver and 3-SAT construction."""
from itertools import product
from random import Random
from scan_affine_intersection import Scan, field_column, indicator, joint_witness, hard_pair, joint_with_merges
from scan_affine_intersection import IDENTITY, CYCLE, MERGE

rng = Random(197113)
columns = tuple(product(range(3), repeat=3))
affine = []
for column in columns:
    try:
        slope, offset = field_column(column)
    except ValueError:
        assert len(set(column)) == 2
    else:
        assert len(set(column)) in (1, 3)
        assert tuple((slope*q+offset) % 3 for q in range(3)) == column
        affine.append(column)
assert len(affine) == 9


def words(m):
    return product((0, 1), repeat=m)


def evaluate(terms, x):
    result = 0
    for coefficient, factors in terms:
        for i, bit in enumerate(x):
            coefficient = coefficient * factors[i][bit] % 3
        result += coefficient
    return result % 3


indicators = 0
for left, right in product(affine, repeat=2):
    for start in range(3):
        for mask in range(8):
            finals = frozenset(q for q in range(3) if (mask >> q) & 1)
            scan = Scan(start, finals, ((0, (left, right)),))
            terms = indicator(scan)
            for x in words(1):
                assert evaluate(terms, x) == scan.accepts(x)
                indicators += 1


def random_scan(m, width, affine_only):
    order = list(range(m))
    rng.shuffle(order)
    def column():
        if affine_only:
            return rng.choice(affine)
        return tuple(rng.randrange(width) for _ in range(width))
    return Scan(rng.randrange(width), frozenset(i for i in range(width) if rng.getrandbits(1)),
                tuple((i, (column(), column())) for i in order))


pairs = yes = no = multiples_of_three = 0
for m in range(11):
    for _ in range(80):
        a = random_scan(m, 3, True)
        b = random_scan(m, rng.randrange(1, 9), False)
        terms = indicator(a)
        count = 0
        for word in words(m):
            assert evaluate(terms, word) == a.accepts(word)
            count += int(a.accepts(word) and b.accepts(word))
        witness = joint_witness(a, b)
        assert (witness is not None) == bool(count)
        if witness is not None:
            assert a.accepts(witness) and b.accepts(witness)
        yes += bool(count)
        no += not count
        multiples_of_three += bool(count) and count % 3 == 0
        pairs += 1
assert min(yes, no, multiples_of_three) > 0

# A singleton with 80 bits has no sampling guarantee. It must still be found.
secret = tuple(rng.randrange(2) for _ in range(80))
affine_scan = Scan(1, frozenset({1}), tuple((i, ((1,1,1), IDENTITY)) for i in range(80)))
target_scan = Scan(1, frozenset({1}), tuple((i, tuple((0, int(bit == secret[i])) for bit in (0,1)))
                                          for i in reversed(range(80))))
assert joint_witness(affine_scan, target_scan) == secret

literal_options = (-2, -1, 1, 2)
short_clauses = [c for k in range(3) for c in product(literal_options, repeat=k)]
formulas = [cs for k in range(3) for cs in product(short_clauses, repeat=k)]
formulas += [tuple(tuple(rng.choice((-3,-2,-1,1,2,3)) for _ in range(rng.randrange(1,4)))
                   for _ in range(rng.randrange(1,4))) for _ in range(150)]
occurrence_words = 0
for cnf in formulas:
    a, b = hard_pair(cnf)
    occurrences = []
    pos = 0
    for clause in cnf:
        for lit in clause:
            occurrences.append((pos, lit))
            pos += 1
        pos += 3
    assert len(a.layers) == pos and sorted(i for i,_ in b.layers) == list(range(pos))
    assert all(c in (IDENTITY,CYCLE,MERGE) for _,cols in a.layers for c in cols)
    occurrence_coords = {i for i,_ in occurrences}
    for scan in (a,b):
        assert all(cols[0] == cols[1] for i,cols in scan.layers if i not in occurrence_coords)
    found = False
    for bits in words(len(occurrences)):
        x = [rng.randrange(2) for _ in range(pos)]
        values = {}
        consistent = True
        blocks = []
        cursor = 0
        for clause in cnf:
            block = False
            for lit in clause:
                i = occurrences[cursor][0]
                bit = bits[cursor]
                x[i] = bit
                cursor += 1
                consistent &= values.setdefault(abs(lit),bit) == bit
                block |= bit == int(lit > 0)
            blocks.append(block)
        assert a.accepts(x) == all(blocks) and b.accepts(x) == consistent
        found |= a.accepts(x) and b.accepts(x)
        occurrence_words += 1
    variables = sorted({abs(lit) for _,lit in occurrences})
    sat = False
    for assignment in words(len(variables)):
        valuation = dict(zip(variables,assignment))
        sat |= all(any(valuation[abs(lit)] == (lit>0) for lit in block) for block in cnf)
    assert found == sat

print(f'{indicators} one-layer indicator values; {pairs} random pairs '
      f'({yes} yes, {no} no, {multiples_of_three} positive multiples of 3); 80-bit witness.')
print(f'{len(formulas)} CNFs and {occurrence_words} occurrence words; all checks passed.')

mixed = 0
for m in range(7):
    for p in range(min(m,3)+1):
        for _ in range(12):
            base = random_scan(m,3,True)
            selected = set(rng.sample(range(m),p))
            merges = [c for c in columns if len(set(c))==2]
            ls = tuple((i,(rng.choice(merges), rng.choice(columns)) if i in selected else cols)
                       for i,cols in base.layers)
            a = Scan(base.start,base.finals,ls)
            b = random_scan(m,rng.randrange(1,6),False)
            w = joint_with_merges(a,b)
            assert (w is not None) == any(a.accepts(x) and b.accepts(x) for x in words(m))
            assert w is None or (a.accepts(w) and b.accepts(w))
            mixed += 1
print(f'{mixed} additional arbitrary-partner comparisons with up to three exceptional layers passed.')
