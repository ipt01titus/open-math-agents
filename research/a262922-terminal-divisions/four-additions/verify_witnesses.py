"""Independent integer replay and exact all-translates checks for each survivor."""
from fractions import Fraction
from math import gcd,lcm
from pathlib import Path
import json
from check_masks import model


def combine(r,M,s,N):
    assert gcd(M,N)==1
    return r+M*((s-r)*pow(M,-1,N)%N),M*N


def strip_supported(n,support):
    while True:
        h=gcd(n,support)
        if h==1:return n
        n//=h


def certify_one(z,row):
    r,M=0,1
    for p,mask,out_exp,s,N in z['choices']:
        r,M=combine(r,M,s,N)
    L,slope,edges,primes=model(row,z['R'],z['words'])
    distance=len(edges)+L
    n=r+M*(distance+2)
    a=n-distance
    b,s=1,Fraction(0)
    actual=[];gcds=[]
    for index in range(a,n):
        assert b!=index*s
        g=gcd(b,index)
        actual.append((index,b,s,g))
        gcds.append(g)
        if g==1:
            b+=index+z['R'];s+=1
        else:
            b//=g;s/=g
    expected=[]
    for word in z['words']:expected.extend((1,)+tuple(word))
    expected.append(1)
    assert gcds[:len(edges)]==expected
    assert all(g>=2 for g in gcds[len(edges):])
    assert b==n*s and s.numerator==1
    # For primitive coordinate pairs, an exterior prime can simultaneously
    # zero both affine forms exactly when it divides their determinant and
    # at least one increment is nonzero modulo that prime. Requiring both
    # increments divisible by every
    # determinant prime ensures all translates stay coprime.
    for index,value,x,g in actual:
        S=M*x
        assert S.denominator==1
        S=S.numerator
        assert M%g==S%g==0
        det=abs((value//g)*(M//g)-(index//g)*(S//g))
        assert det>0 and strip_supported(det,gcd(M//g,S//g))==1
    for h in (0,1,7,103):
        value=1
        for index,base,x,g in actual:
            assert value==base+h*M*x
            assert gcd(value,index+h*M)==g
            value=value+index+h*M+z['R'] if g==1 else value//g
        last_index=n+h*M
        last_gcd=gcd(value,last_index)
        assert last_gcd>1 and value//last_gcd==1
    return dict(R=z['R'],row=z['row'],words=z['words'],reset=n,first_add=a,stride=M,reset_denominator=s.denominator,final_gcd=gcds[-1],next_constant=1)

if __name__=='__main__':
    if not __debug__:raise SystemExit('Run without -O')
    w=Path(__file__).parent
    rows=json.loads((w/'parameters-4.json').read_text())
    survivors=json.loads((w/'survivors-4.json').read_text())
    proofs=[certify_one(z,rows[z['row']]) for z in survivors]
    (w/'witnesses-4.json').write_text(json.dumps(proofs,indent=2)+'\n')
    for p in proofs:print(p['R'],p['row'],'reset',p['reset'],'stride',p['stride'],'last gcd',p['final_gcd'])
    print(len(proofs),'positive excursion families verified on every nonnegative translate')
