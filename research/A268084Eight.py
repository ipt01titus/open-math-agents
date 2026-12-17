"""A268084. Computer-assisted exclusion of exactly eight positive runs.

Run with Python 3 and z3-solver==5.5.0.0. No other files are required.
This is a separate SMT calculation, not a Lean proof. No bound is placed on
the eight run lengths. 'unsat' rules out a mixed word of length 4k+3 with
at most k different abelian-square types. A type records the two letter
counts in one half. Call a type mixed when both counts are positive.

Suppose such a word exists. Reverse and rename letters so that run zero
is of letter 0 and the first run is no longer than the last. Take m to be
the true number of mixed types. Let A, B count the pure types of letters
0, 1 respectively, adding any slack k-A-B-m to A. The five-run inequalities
used below are AbelianSquareObstruction.side from A268084Rigidity.lean,
with run caps 2A+1 and 2B+1.

Every constructed line segment consists of types that must be present.
We only need lower bounds for the size of each segment and their pairwise
unions. Unsatisfiability of these necessary conditions suffices.
"""
from itertools import combinations

import z3 as z


def intervals(lengths):
    """Yield (index triple, varying letter, fixed count, tests, lows, highs).

    Cut in runs left, mid, right, allowing a cut at a boundary. Write a for
    the middle letter and b for the other. The open intervals of runs have
    a-counts x,y and b-counts u,v. End runs can be used in part.

    With two b ends, a is fixed and the middle cut must equalize a.
    The common b count can be any positive integer in both ranges.
    Otherwise b is fixed on at least one side. Equalize b first, then use
    Extremal.span in A268084Seven.lean to vary the common a count d.
    Indeed the number of middle a's taken on the left must lie in
    [0,z] intersect [d-x-X,d-x] intersect [y+z-d,y+Y+z-d].
    Nonempty intersection is exactly the stated lower/upper tests.
    """
    n = len(lengths)
    for mid in range(1,n-1):
        z0 = lengths[mid]
        for left in range(mid):
            for right in range(mid+1,n):
                left_a = (mid-left) % 2 == 0
                right_a = (right-mid) % 2 == 0
                x = sum(lengths[mid-2:left:-2]) if mid-left > 2 else 0
                y = sum(lengths[mid+2:right:2])
                u = sum(lengths[mid-1:left:-2])
                v = sum(lengths[mid+1:right:2])
                s, t = lengths[left], lengths[right]
                key = (left,mid,right)
                if not left_a and not right_a:
                    a = (x+y+z0)/2  # Z3 integer division
                    yield (key, 1-mid%2, a, [a*2 == x+y+z0, a>=x, a>=y],
                           [1,u,v], [u+s,v+t])
                else:
                    b = u if left_a else v  # at least one whole b run
                    if left_a and right_a:
                        tests = [u==v]
                    elif left_a:
                        tests = [v<=u,u<=v+t]
                    else:
                        tests = [u<=v,v<=u+s]
                    X = s if left_a else 0
                    Y = t if right_a else 0
                    yield (key, mid%2, b, tests,
                           [1,x,y,(x+y+z0+1)/2],
                           [x+X+z0,y+Y+z0,(x+y+z0+X+Y)/2])


def check():
    solver = z.SolverFor("QF_LIA")
    L = z.IntVector('r',8)
    A, B, m = z.Ints('A B m')
    solver.add(*[x>0 for x in L], z.Sum(L)==4*(A+B+m)+3,
               z.Sum(L)>8, m>=1, L[0]<=L[-1])
    solver.add(*[x<=2*(B if i%2 else A)+1 for i,x in enumerate(L)])
    for i in range(4):
        solver.add(L[i]+L[i+2]+L[i+4]<4*(B if i%2 else A)+2+2*m)
    lines = {}
    for j, (key,axis,fixed,tests,lo,hi) in enumerate(intervals(L)):
        size = z.Int('s'+str(j))
        solver.add(0<=size, size<=m)
        # The disjunction means size >= min(hi) - max(lo) + 1.
        solver.add(z.Implies(z.And(tests),
                             z.Or([size>=u-v+1 for u in hi for v in lo])))
        lines[key] = size,axis,fixed,lo,hi
    pairs = list(combinations(combinations(range(8), 3), 2))
    for left, right in pairs:
        s,i,b,l,h = lines[left]
        t,j,c,x,y = lines[right]
        if i == j:
            # Parallel segments on different lines, or separated on one.
            disjoint = z.Or(b!=c, z.Or([u<v for u in h for v in x]),
                            z.Or([u<v for u in y for v in l]))
            solver.add(z.Implies(disjoint, s+t<=m))
        else:
            # Perpendicular segments can share only their crossing point.
            solver.add(z.Or(s+t<=m, z.And(s+t<=m+1,
                       *[u<=c for u in l], *[u>=c for u in h],
                       *[u<=b for u in x], *[u>=b for u in y])))
    result = solver.check()
    print(len(lines), "intervals,", len(pairs), "pairs,", result)
    if result != z.unsat:
        raise SystemExit("Inconclusive")


if __name__ == "__main__":
    check()
