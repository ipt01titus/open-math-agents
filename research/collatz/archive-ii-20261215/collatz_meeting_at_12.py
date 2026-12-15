"""Relative natural density of first meeting at step 12 for n=2031+4096u.

The target after 11 shortcut steps is v=2170+2*3**7*u; step 12
is below n. Earlier meeting is equivalent to a smaller ancestor of v.
Inverse words of h steps and a odd inverses have gain 3**a/2**h
and endpoint (2**h*v-offset)/3**a. At any finite cutoff, larger gain
wins for large u. At equal gain the 2170 audit below excludes a smaller
ancestor. For transfer to unrestricted physical visitor times use (3),
Section 8 of https://rstation.ai/problems/collatz/papers/177/v1 .
For concentration on the subprogression use the first-crossing bound
and stopped squared gains in Section 2 of paper 178/v1 at the same site.

Python 3 standard library. Run with assertions enabled.
"""
from collections import defaultdict
from fractions import Fraction as F

ROOT = 2170
GAIN = F(2187, 2048)
A = 20
H = 1024


def step(x):
    return (3*x+1)//2 if x%2 else x//2


def check_reference():
    x = 2031
    odd = 0
    for _ in range(11):
        odd += x%2
        x = step(x)
    assert (x, odd, step(x)) == (ROOT, 7, 1085)
    hits = []
    for w in range(1, int(ROOT/GAIN)+1):
        x, h, a = w, 0, 0
        while x != 1:
            if x == ROOT:
                hits.append((w,h,a))
            a += x%2
            x = step(x)
            h += 1
            assert h <= 115
    assert hits == [(2031,11,7)]


def crosses(h,a):
    return 2048*3**a > 2187*2**h


def finite_mass():
    levels = [set() for _ in range(A+1)]

    def visit(h,a,x,c):
        if crosses(h,a):
            assert a > 7
            m = 3**a
            z = (c*pow(2**h,-1,m))%m
            assert (z-ROOT)%2187 == 0
            levels[a].add((z-ROOT)//2187)
            return
        if not crosses(h+A-a,A):
            return
        mod = 3**max(0,7-a)
        visit(h+1,a,(2*x)%mod,2*c)
        if mod == 1 or x%3 == 2:
            visit(h+1,a+1,(2*x-1)//3%max(1,mod//3),2*c+3**a)

    visit(0,0,ROOT,0)
    mass = F()
    for a in range(8,A+1):
        levels[a] = {z for z in levels[a] if all(
            z%3**(i-7) not in levels[i] for i in range(8,a))}
        mass += F(len(levels[a]),3**(a-7))
    return mass


def remaining_mass_bound():
    states = {(0,ROOT):1}
    mass = F()
    for h in range(1,H+1):
        following = defaultdict(int)
        for (a,x),count in states.items():
            mod = 3**max(0,7-a)
            following[a,(2*x)%mod] += count
            if mod > 1 and x%3 != 2:
                continue
            if crosses(h,a+1):
                if a+1 > A:
                    mass += F(count,3**(a+1-7))
            else:
                following[a+1,(2*x-1)//3%max(1,mod//3)] += count
        states = following
    # Conditional word mass at a crossing is <=2048/2**h.
    # At least 5h/8 odds are needed since 3**5 < 2**8. Apply Markov
    # to (5/3)**odd under unbiased binary words and sum the geometric tail.
    assert F(4,3)**8/F(5,3)**5 < F(97,100)**8
    return mass + 2048*F(100,3)*F(97,100)**(H+1)


def concentration_bound(r=28, even_limit=32):
    stops = defaultdict(int)
    skipped = defaultdict(int)

    def visit(x,a,e):
        if a == r:
            stops[e] += 1
            return
        if x%3 == 0:
            return
        d = int(x%3 == 1)
        while e+d <= even_limit:
            visit((2**(d+1)*x-1)//3,a+1,e+d)
            d += 2
        skipped[a+1,e+d] += 1

    visit(ROOT,0,0)
    def square_gain(a,e):
        return F(9,4)**a*F(1,4)**e
    exact = sum(count*square_gain(r,e) for e,count in stops.items())
    # Skipped sibling gains squared are geometric with ratio 1/16.
    # Every remaining odd step multiplies total squared gain by <=12/5.
    rest = sum(count*square_gain(a,e)*F(16,15)*F(12,5)**(r-a)
               for (a,e),count in skipped.items())
    return (exact+rest)/GAIN**2


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions (omit -O).")
    check_reference()
    finite = finite_mass()
    assert finite == F(268820,531441)
    lower = 1-finite-remaining_mass_bound()
    upper = 1-finite
    special = 1-concentration_bound()
    assert lower > F(45559,100000) and upper < F(49417,100000)
    assert special > F(98137,100000)
    print("Conditional on paper 177, all lifts:", float(lower), float(upper))
    print("Conditional on papers 177 and 178, lifts with 3**21 dividing u, lower bound:", float(special))
