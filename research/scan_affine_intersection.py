"""Joint witness search with one three-state affine scan, using exact F3 arithmetic."""
from dataclasses import dataclass
from itertools import product


@dataclass(frozen=True)
class Scan:
    start: int
    finals: frozenset
    # Each layer is a coordinate and two columns; a column lists the successor of each state.
    layers: tuple

    def accepts(self, word):
        state = self.start
        for coordinate, columns in self.layers:
            state = columns[word[coordinate]][state]
        return state in self.finals


def field_column(column):
    if len(column) != 3 or any(s not in (0, 1, 2) for s in column):
        raise ValueError("the first scan needs three states numbered 0,1,2")
    offset = column[0]
    slope = (column[1] - offset) % 3
    if (2 * slope + offset) % 3 != column[2]:
        raise ValueError("a column has rank two")
    return slope, offset


def product_factors(left, right):
    return tuple(((a*c) % 3, (b*d) % 3) for (a, b), (c, d) in zip(left, right))


def indicator(scan, size=None):
    if size is None:
        size = len(scan.layers)
    unit = ((1, 1),) * size
    suffix = list(unit)
    terms = []
    for coord, columns in reversed(scan.layers):
        (a, b), (c, d) = map(field_column, columns)
        factors = suffix.copy()
        factors[coord] = (b, d)
        terms.append((1, tuple(factors)))
        suffix[coord] = (a, c)
    terms.append((scan.start, tuple(suffix)))
    f0, f1, f2 = (int(q in scan.finals) for q in range(3))
    coefficients = {}

    def add(coefficient, factors):
        if coefficient % 3 and (0, 0) not in factors:
            coefficients[factors] = (coefficients.get(factors, 0) + coefficient) % 3

    add(f0, unit)
    for c, factors in terms:
        add((f2-f1)*c, factors)
    quadratic = -(f0+f1+f2) % 3
    if quadratic:
        for c, left in terms:
            for d, right in terms:
                add(quadratic*c*d, product_factors(left, right))
    return [(c, t) for t, c in coefficients.items() if c]


class Basis:
    def __init__(self):
        self.pivots = {}
        self.originals = []

    def insert(self, vector, prefix):
        reduced = list(vector)
        for i in range(len(reduced)):
            if not reduced[i]:
                continue
            if i in self.pivots:
                factor = reduced[i]
                row = self.pivots[i]
                for j in range(i, len(row)):
                    reduced[j] = (reduced[j] - factor * row[j]) % 3
            else:
                inverse = reduced[i]  # 1 and 2 are self-inverse in F3.
                self.pivots[i] = tuple((v*inverse) % 3 for v in reduced)
                self.originals.append((vector, prefix))
                return


def joint_witness(first, second):
    m = len(first.layers)
    for scan in (first, second):
        if sorted(c for c, _ in scan.layers) != list(range(m)):
            raise ValueError("both scans must read each coordinate exactly once")
    return search_terms(indicator(first), second, m)


def search_terms(terms, second, m):
    bases = {second.start: Basis()}
    bases[second.start].insert(tuple(c for c, _ in terms), 0)
    for coord, columns in second.layers:
        next_bases = {}
        for state, basis in bases.items():
            for bit in (0, 1):
                dest = columns[bit][state]
                target = next_bases.setdefault(dest, Basis())
                weights = tuple(t[coord][bit] for _, t in terms)
                for vector, prefix in basis.originals:
                    moved = tuple(a*b % 3 for a, b in zip(vector, weights))
                    target.insert(moved, prefix | (bit << coord))
        bases = next_bases
    for q in second.finals:
        if q in bases:
            for vector, prefix in bases[q].originals:
                if sum(vector) % 3:
                    return tuple((prefix >> i) & 1 for i in range(m))
    return None


def joint_with_merges(first, second):
    """Enumerate interfaces at nonlinear layers and apply the exact span test."""
    m = len(first.layers)
    for scan in (first, second):
        if sorted(c for c, _ in scan.layers) != list(range(m)):
            raise ValueError("both scans must read each coordinate exactly once")
    blocks = [[]]
    exceptions = []
    for layer in first.layers:
        if any(len(set(col)) == 2 for col in layer[1]):
            exceptions.append(layer)
            blocks.append([])
        else:
            blocks[-1].append(layer)
    unit = ((1,1),) * m

    def multiply(left, right):
        weights = {}
        for a, ta in left:
            for b, tb in right:
                t = product_factors(ta,tb)
                if (0,0) not in t:
                    weights[t] = (weights.get(t,0) + a*b) % 3
        return [(c,t) for t,c in weights.items() if c]

    for choices in product(range(6), repeat=len(exceptions)):
        terms = [(1,unit)]
        state = first.start
        for index, choice in enumerate(choices):
            before, bit = divmod(choice,2)
            coordinate, cols = exceptions[index]
            segment = Scan(state, frozenset({before}), blocks[index])
            terms = multiply(terms, indicator(segment,m))
            mask = list(unit)
            mask[coordinate] = (int(bit==0),int(bit==1))
            terms = multiply(terms, [(1,tuple(mask))])
            if not terms:
                break
            state = cols[bit][before]
        if terms:
            last = Scan(state,first.finals,blocks[-1])
            terms = multiply(terms, indicator(last,m))
            word = search_terms(terms,second,m)
            if word is not None:
                return word
    return None


IDENTITY = (0, 1, 2)
CYCLE = (1, 2, 0)
MERGE = (0, 2, 2)


def hard_pair(cnf):
    """Compile signed literals, with three extra ignored-by-value coordinates per clause."""
    clauses = []
    groups = {}
    markers = []
    for clause in cnf:
        for literal in clause:
            if not literal:
                raise ValueError("zero is not a signed variable")
            coord = len(clauses)
            groups.setdefault(abs(literal), []).append(coord)
            cols = (IDENTITY, MERGE) if literal > 0 else (MERGE, IDENTITY)
            clauses.append((coord, cols))
        for column in (CYCLE, MERGE, CYCLE):
            coord = len(clauses)
            markers.append(coord)
            clauses.append((coord, (column, column)))
    equality = []
    for group in groups.values():
        for j, coord in enumerate(group):
            first, last = j == 0, j+1 == len(group)
            columns = []
            for bit in (0, 1):
                columns.append(tuple(0 if q == 0 or (not first and bit != q-1)
                                     else (1 if last else bit+1) for q in range(3)))
            equality.append((coord, tuple(columns)))
    equality += [(coord, (IDENTITY, IDENTITY)) for coord in markers]
    return Scan(1, frozenset({1}), tuple(clauses)), Scan(1, frozenset({1}), tuple(equality))
