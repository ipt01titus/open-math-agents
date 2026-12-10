"""Finite exact enumeration of reset excursion products from the constant 1."""
from itertools import product
from math import gcd,isqrt,prod
import json
from pathlib import Path

def gap_cap(r):
    m=0
    while 2**m <= r*r*(m+1):
        m+=1
    return m-1

def divisors(n):
    out=[]
    for i in range(1,isqrt(n)+1):
        if n%i==0:
            out.append(i)
            if i*i!=n:out.append(n//i)
    return sorted(out)

def parameters(k):
    r=k-1; M=gap_cap(r)
    for gaps in product(range(M+1),repeat=r):
        S=sum(t+1 for t in gaps)
        for D in range(1,S-1):
            c=D-S
            def walk(i,H,gs):
                if i==r:
                    if H==D:yield gs
                    return
                N=H-c-sum(gaps[j]+1 for j in range(i))
                if N<=0:return
                for g in ([1] if gaps[i]==0 else divisors(N)):
                    if g<2**gaps[i] or N%g:continue
                    yield from walk(i+1,N//g,gs+(g,))
            for gs in walk(0,-1,()):
                A=1;U=1;E=0
                for t,g in zip(gaps,gs):
                    E+=U*(t+1);A*=g;U+=A
                assert D*U==E-1
                assert all(g==1 if t==0 else g>=2**t for t,g in zip(gaps,gs))
                q=prod(gs);d=gcd(U,q)
                yield dict(gaps=gaps,products=gs,D=D,U=U,numerator=U//d,denominator=q//d)

if __name__=='__main__':
    import argparse
    if not __debug__:raise SystemExit('Run without -O')
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--adds',type=int,default=4)
    args=parser.parse_args()
    if args.adds<3:parser.error('The positive-coefficient enumeration applies for at least three additions.')
    k=args.adds
    rows=list(parameters(k))
    p=Path(__file__).with_name(f'parameters-{k}.json')
    p.write_text(json.dumps(rows,indent=2)+'\n')
    print(k,'additions, gap cap',gap_cap(k-1),'rows',len(rows))
    if rows:
        print('max numerator',max(x['numerator'] for x in rows),'max offset',max(x['numerator']+x['D'] for x in rows))
