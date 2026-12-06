"""Count and find common words using the XOR periods of two explicit scan tables.

The table format is (coordinate, (zero_column, one_column)) per layer. Start
and sole final state are zero. Bit i of an integer word is coordinate i.
"""

from dataclasses import dataclass
from typing import Optional

from scan_quadratic_joint import combine


def reduce_vector(pivots, x):
    for bit in sorted(pivots, reverse=True):
        if x & (1 << bit):
            x ^= pivots[bit]
    return x


def echelon(columns):
    pivots = {}
    for value in columns:
        x = value
        while x:
            bit = x.bit_length() - 1
            if bit not in pivots:
                pivots[bit] = x
                break
            x ^= pivots[bit]
    return pivots


def preimage(columns, target):
    """One coefficient vector for the target and a basis for the dependency space."""
    pivots, kernel = {}, []
    for i, x in enumerate(columns):
        coeff = 1 << i
        while x:
            bit = x.bit_length() - 1
            if bit not in pivots:
                pivots[bit] = (x, coeff)
                break
            row, witness = pivots[bit]
            x ^= row
            coeff ^= witness
        if not x:
            kernel.append(coeff)
    coeff = 0
    while target:
        bit = target.bit_length() - 1
        if bit not in pivots:
            return None
        row, witness = pivots[bit]
        target ^= row
        coeff ^= witness
    return coeff, kernel


@dataclass(frozen=True)
class Flat:
    origin: int
    basis: tuple


def intersect(a, b):
    if a is None or b is None:
        return None
    if a == b:
        return a
    solution = preimage(a.basis + b.basis, a.origin ^ b.origin)
    if solution is None:
        return None
    coeff, kernel = solution
    mask = (1 << len(a.basis)) - 1
    return Flat(a.origin ^ combine(a.basis, coeff & mask),
                tuple(combine(a.basis, k & mask) for k in kernel))


def glue(low, high, bit):
    """The two given slices belong to one transporter, hence their union is affine."""
    if high is None:
        return low
    origin = high.origin ^ bit
    if low is None:
        return Flat(origin, high.basis)
    # Translation by the difference of the origins exchanges the two slices.
    return Flat(low.origin, low.basis + (origin ^ low.origin,))


def validate(table):
    n = len(table)
    if sorted(i for i, _ in table) != list(range(n)):
        raise ValueError("the rows must visit each coordinate exactly once")
    width = len(table[0][1][0]) if n else 1
    if width == 0:
        raise ValueError("empty state alphabet")
    for _, cols in table:
        if len(cols) != 2 or any(len(col) != width or any(q < 0 or q >= width for q in col)
                                 for col in cols):
            raise ValueError("invalid transition columns")
    return width


def periods(table):
    """Bottom-up affine transporters for every pair of residual languages."""
    width = validate(table)
    states = range(width)
    zero = Flat(0, ())
    suffix = [[zero if (p == 0) == (q == 0) else None for q in states] for p in states]
    for coordinate, (left, right) in reversed(table):
        new = [[None] * width for _ in states]
        for p in states:
            for q in range(p + 1):
                low = intersect(suffix[left[p]][left[q]], suffix[right[p]][right[q]])
                high = intersect(suffix[left[p]][right[q]], suffix[right[p]][left[q]])
                new[p][q] = new[q][p] = glue(low, high, 1 << coordinate)
        suffix = new
    return suffix[0][0].basis


def quotient_counts(table, labels):
    """For each accepted syndrome, store its word count and one representative."""
    states = {(0, 0): (1, 0)}
    for coordinate, cols in table:
        new = {}
        for (q, syndrome), (count, word) in states.items():
            for bit in (0, 1):
                key = (cols[bit][q], syndrome ^ (labels[coordinate] if bit else 0))
                if key in new:
                    old, sample = new[key]
                    new[key] = (old + count, sample)
                else:
                    new[key] = (count, word | (bit << coordinate))
        states = new
    return {s: record for (q, s), record in states.items() if q == 0}


@dataclass(frozen=True)
class Result:
    dimension: int
    count: int
    witness: Optional[int]
    method: str


def dense_result(left, right, u, v, pivots):
    n = len(left)
    labels = [reduce_vector(pivots, 1 << i) for i in range(n)]
    a, b = quotient_counts(left, labels), quotient_counts(right, labels)
    total = 0
    witness = None
    for s in a.keys() & b.keys():
        na, x = a[s]
        nb, y = b[s]
        total += na * nb
        if witness is None:
            coeff, _ = preimage(u + v, x ^ y)
            witness = x ^ combine(u, coeff & ((1 << len(u)) - 1))
    count, remainder = divmod(total, 1 << len(pivots))
    assert remainder == 0
    return Result(n - len(pivots), count, witness, "syndromes")


class OrbitList:
    """One word per period coset, on the smaller of the accepted and rejected sides."""

    def __init__(self, table, basis):
        self.table = table
        self.pivots = set(echelon(basis))
        self.orbit_size = 1 << len(basis)
        width = len(table[0][1][0]) if table else 1
        self.suffix = [[(int(q == 0), int(q != 0)) for q in range(width)]]
        for coordinate, (lo, hi) in reversed(table):
            before = self.suffix[-1]
            if coordinate in self.pivots:
                after = [before[lo[q]] for q in range(width)]
            else:
                after = [tuple(before[lo[q]][s] + before[hi[q]][s] for s in (0, 1))
                         for q in range(width)]
            self.suffix.append(after)
        self.suffix.reverse()
        yes, no = self.suffix[0][0]
        self.complement = no < yes
        self.size = min(yes, no)

    def histogram(self, pivots, rejected=None):
        side = self.complement if rejected is None else rejected
        bins = {}
        stack = [(0, 0, 0)]
        while stack:
            i, state, word = stack.pop()
            if self.suffix[i][state][side] == 0:
                continue
            if i == len(self.table):
                key = reduce_vector(pivots, word)
                bins[key] = bins.get(key, 0) + 1
                continue
            coord, (zero, one) = self.table[i]
            stack.append((i + 1, zero[state], word))
            if coord not in self.pivots:
                stack.append((i + 1, one[state], word | (1 << coord)))
        return bins


def orbit_count(left, right, u, v, pivots):
    a, b = left.histogram(pivots), right.histogram(pivots)
    pairs = sum(a[s] * b[s] for s in a.keys() & b.keys())
    rare_joint = pairs << (len(u) + len(v) - len(pivots))
    if left.complement and right.complement:
        return ((1 << len(left.table)) - left.size * left.orbit_size
                - right.size * right.orbit_size + rare_joint)
    if left.complement:
        return right.size * right.orbit_size - rare_joint
    if right.complement:
        return left.size * left.orbit_size - rare_joint
    return rare_joint


def pinned(table, coordinate, value):
    """The residual ignores the pinned coordinate; its two columns are identical."""
    return [(i, (cols[value], cols[value]) if i == coordinate else cols) for i, cols in table]


def orbit_result_count(left, right):
    u, v = periods(left), periods(right)
    return orbit_count(OrbitList(left, u), OrbitList(right, v), u, v, echelon(u + v))


def solve(left, right, method="auto"):
    if len(left) != len(right):
        raise ValueError("different word lengths")
    if method not in ("auto", "syndromes", "orbits"):
        raise ValueError("unknown counting method")
    n = len(left)
    u, v = periods(left), periods(right)
    pivots = echelon(u + v)
    d = n - len(pivots)
    if method == "syndromes":
        return dense_result(left, right, u, v, pivots)
    a, b = OrbitList(left, u), OrbitList(right, v)
    if method == "auto" and (1 << d) <= 1 + a.size + b.size:
        return dense_result(left, right, u, v, pivots)
    count = orbit_count(a, b, u, v, pivots)
    if not count:
        return Result(d, 0, None, "orbits")
    word = 0
    for i in range(n):
        low, other_low = pinned(left, i, 0), pinned(right, i, 0)
        if orbit_result_count(low, other_low):
            left, right = low, other_low
        else:
            left, right = pinned(left, i, 1), pinned(right, i, 1)
            word |= 1 << i
    return Result(d, count, word, "orbits")

def outside_witness(acceptor, other):
    """Decide intersection in polynomial time per rejected period coset of acceptor.

    The other scan may use unrelated periods and any variable order. Each set
    of prefixes ending in the same state is truncated to k+1 distinct residues.
    """
    if len(acceptor) != len(other):
        raise ValueError("different word lengths")
    validate(other)
    u = periods(acceptor)
    pivots = echelon(u)
    forbidden = OrbitList(acceptor, u).histogram(pivots, rejected=True)
    cap = len(forbidden) + 1
    states = {0: {0: 0}}
    for coord, columns in other:
        label = reduce_vector(pivots, 1 << coord)
        following = {}
        for state, samples in states.items():
            for bit in (0, 1):
                dest = following.setdefault(columns[bit][state], {})
                for residue, word in samples.items():
                    if len(dest) == cap:
                        break
                    key = residue ^ (label if bit else 0)
                    dest.setdefault(key, word | (bit << coord))
        states = following
    return next((word for s, word in states.get(0, {}).items() if s not in forbidden), None)


def find_witness(left, right):
    """Choose the cheaper counting bound or either one-sided exclusion bound."""
    if len(left) != len(right):
        raise ValueError("different word lengths")
    u, v = periods(left), periods(right)
    a, b = OrbitList(left, u), OrbitList(right, v)
    d = len(left) - len(echelon(u + v))
    cost = min(1 << d, 1 + a.size + b.size)
    reject_a = a.suffix[0][0][1]
    reject_b = b.suffix[0][0][1]
    if 1 + min(reject_a, reject_b) <= cost:
        return outside_witness(left, right) if reject_a <= reject_b else outside_witness(right, left)
    return solve(left, right).witness
