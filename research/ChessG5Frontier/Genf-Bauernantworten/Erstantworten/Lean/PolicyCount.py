"""Exact policy exclusions implied by the two-ply pairing lemma.

Standard library only. Input and output labels are White's first moves in
rank-normalized coordinates. D_i is the double in file i, S_i the single.
"""
from itertools import permutations, product
from math import factorial as fac, perm, comb
from fractions import Fraction


def exact(n,k,bijective):
    # Intersection of k specified events T(T(S_i))=D_i.
    # r internal intermediate labels among S_1,...,S_k give r oriented
    # disjoint pairs i->j, with T(S_j)=D_i and T(D_i)=D_j then forced.
    total = 0
    for r in range(k//2+1):
        pairings = fac(k) // (fac(k-2*r)*fac(r))
        choices = perm(n-2*k if bijective else n-k-r, k-2*r)
        rest = n-2*k+r
        total += pairings * choices * (fac(rest) if bijective else n**rest)
    return total


def histogram(n,m,bijective):
    """Number of maps satisfying exactly j events, by binomial inversion."""
    weights = [comb(m,k)*exact(n,k,bijective) for k in range(m+1)]
    return [sum((-1)**(k-j)*comb(k,j)*weights[k] for k in range(j,m+1)) for j in range(m+1)]


def brute(n,m,bijective):
    hist = [0]*(m+1)
    maps = permutations(range(n)) if bijective else product(range(n),repeat=n)
    for t in maps:
        hist[sum(t[t[i]] == m+i for i in range(m))] += 1
    return hist


def run():
    for bij in (False,True):
        for n in range(2, (9 if bij else 7)):
            for m in range(1, n//2+1):
                assert histogram(n,m,bij)==brute(n,m,bij)
        hist = histogram(20,8,bij)
        assert sum(hist)==(fac(20) if bij else 20**20)
        print('Permutations' if bij else 'All maps')
        print('Counts by number of violations (0 to 8):',hist)
        print('Excluded:',sum(hist[1:]),'of',sum(hist))
        share=Fraction(sum(hist[1:]),sum(hist))
        print('Fraction:',share, f'({float(share)*100:.6f}%)')


if __name__=='__main__':
    run()
