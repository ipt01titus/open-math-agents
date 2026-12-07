"""Cubic positive exact covers: fixed scanner tables, a planted sampler and cover-preserving padding."""
from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import comb

from scan_conditional_marginals import mask_pair

CAP = ((2, 4, 5), (1, 2, 5), (0, 1, 3), (0, 3, 5), (1, 2, 4), (0, 3, 4))
UNIQUE = ((1, 3, 5), (2, 4, 5), (0, 2, 5), (0, 2, 3), (0, 1, 4), (1, 3, 4))


def validate(rows):
    r = len(rows)
    counts = Counter(v for row in rows for v in row)
    if not r or any(len(row) != 3 for row in rows) or counts != {v: 3 for v in range(r)}:
        raise ValueError("expected r triples with three occurrences of every label 0..r-1")


def scanners(rows):
    validate(rows)
    occurrences = [[] for _ in rows]
    first = []
    for row in rows:
        for j,v in enumerate(row):
            i = len(first)
            occurrences[v].append(i)
            # Before the last port, 0 and 1 remember the number seen; 2 is the sink.
            cols = ((0,1,2),(1,2,2)) if j < 2 else ((2,0,2),(0,2,2))
            first.append((i,cols))
    eq = (((0,0,2),(1,1,2)), ((0,2,2),(2,1,2)), ((0,2,2),(2,0,2)))
    second = [(i,cols) for block in occurrences for i,cols in zip(block,eq)]
    return mask_pair(first,second,1)


def covers(rows):
    validate(rows)
    if len(rows) % 3:
        return
    for choice in combinations(range(len(rows)),len(rows)//3):
        active = frozenset(choice)
        if all(sum(v in active for v in row) == 1 for row in rows):
            yield active


def word(rows, cover):
    return "".join("1" if v in cover else "0" for row in rows for v in row)+"00"


def planted(s, rng):
    if s < 1:
        raise ValueError("positive number of selected variables required")
    r = 3*s
    active = frozenset(rng.sample(range(r),s))
    on = [v for v in range(r) if v in active for _ in range(3)]
    off = [v for v in range(r) if v not in active for _ in range(3)]
    rng.shuffle(on)
    rng.shuffle(off)
    rows = []
    for a in on:
        row = [off.pop(),off.pop()]
        row.insert(rng.randrange(3),a)
        rows.append(tuple(row))
    return tuple(rows),active


def parity_basis(rows):
    validate(rows)
    basis = {}
    for row in rows:
        v = 0
        for j in row:
            v ^= 1 << j
        while v:
            j = v.bit_length()-1
            if j not in basis:
                basis[j] = v
                break
            v ^= basis[j]
    return basis


def kernel_dimension(rows):
    return len(rows)-len(parity_basis(rows))


def parity_covers(rows):
    """Enumerate the affine odd solutions, checking exact row counts before yielding."""
    r = len(rows)
    basis = parity_basis(rows)
    free = sorted(set(range(r))-basis.keys())
    # All ones is a particular odd solution even for repeated occurrences.
    for seed in range(1 << len(free)):
        v = sum((seed >> i & 1) << j for i,j in enumerate(free))
        for j in sorted(basis):
            if bin(v & basis[j]).count("1") % 2:
                v |= 1 << j
        active = frozenset(i for i in range(r) if not (v >> i & 1))
        if all(sum(j in active for j in row) == 1 for row in rows):
            yield active


def planted_moments(s):
    """Exact E[2^nullity] and E[number of alternative covers] over labeled port permutations."""
    if s < 1:
        raise ValueError("positive s required")
    kernel = Fraction()
    for i in range(s+1):
        for j in range(2*s+1):
            d = 3*(j-i)
            if d < 0 or d % 2 or d//2 > 3*(s-i):
                continue
            kernel += Fraction(comb(s,i)*comb(2*s,j)*2**(3*i)*comb(3*(s-i),d//2),
                               comb(6*s,3*j))
    alternate = sum((Fraction(comb(s,j)*comb(2*s,j)*8**j,comb(6*s,3*j))
                     for j in range(1,s+1)),Fraction())
    return kernel,alternate


def splice(left, right, a, b):
    """Exchange one incidence at each marked variable; right labels get a fixed offset."""
    validate(left)
    validate(right)
    offset = len(left)
    left_copy = [list(row) for row in left]
    right_copy = [[offset+v for v in row] for row in right]
    left_row = next(row for row in left_copy if a in row)
    right_row = next(row for row in right_copy if b+offset in row)
    left_row[left_row.index(a)] = b+offset
    right_row[right_row.index(b+offset)] = a
    return tuple(tuple(row) for row in left_copy+right_copy)


def padded(core, s=None):
    """A single extension per old cover, with at least s independent twin-column nullvectors."""
    if s is None:
        s = max(3,len(core))
    if s < 3:
        raise ValueError("at least three twin groups required")
    twins = tuple((i,s+i,2*s+(i+j)%s) for i in range(s) for j in range(3))
    # CAP has the covers {0,2} and {2,3}: bit 2 always on, bit 0 free.
    attachment = splice(CAP,twins,2,2*s)
    return splice(core,attachment,0,0)
