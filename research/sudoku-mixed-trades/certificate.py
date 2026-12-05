"""Verify integral upper bounds from weighted rank inequalities. No LP solver is used."""
from collections import Counter
from fractions import Fraction
from math import comb
from pathlib import Path
import sys
from count import data, fibres, rows

GRIDS=6670903752021072936960
DEN=10**8


def system(w):
    *_,weights,plain,filtered = data(w)
    exact=fibres(weights,filtered,filtered)
    ends=fibres(weights,filtered,plain)
    right={}
    for n in range(28):
        for d in range(55):
            right['point',d,n]=exact[n][d]
            right['chain',d,n]=ends[n][d]
    caps={(int(a),int(b),int(c)):GRIDS*int(x) for a,b,c,x in rows(w/'matrix.txt.margins')}
    return right,caps


def column(shape):
    k=sum(shape)
    for n,m in Counter(shape).items():
        d=k-n
        yield ('point',d,n),Fraction(m)
        for b in range(n,28):
            yield ('chain',d,b),Fraction(m*comb(27,b),comb(27,n))


def bound(interval,right,caps,dual):
    lo,hi=interval
    assert all(v>=0 and r in right for r,v in dual.items())
    cost=sum(right[r]*v for r,v in dual.items())
    for shape,cap in caps.items():
        if not cap or not lo<=sum(shape)<=hi:continue
        coverage=sum(dual.get(r,0)*v for r,v in column(shape))
        cost+=max(0,1-coverage)*cap
    return cost.numerator//cost.denominator


if __name__=='__main__':
    w=Path(sys.argv[1]);right,caps=system(w)
    cert={}
    for a,b,typ,d,n,v in rows(Path(sys.argv[2])):
        cert.setdefault((int(a),int(b)),{})[typ,int(d),int(n)]=Fraction(int(v),DEN)
    for interval in ((0,81),(23,30)):
        print('dual',*interval,bound(interval,right,caps,cert[interval]))
