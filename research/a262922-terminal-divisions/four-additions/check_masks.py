"""Exact local residue masks for fixed internal affine words."""
from fractions import Fraction

STATS={"partitions":0,"balls":0}
from math import gcd,isqrt,prod
from itertools import product
import json
from pathlib import Path


def valuation(n,p,cap):
    n=abs(n)
    if n==0:return cap
    e=0
    while e<cap and n%p==0:n//=p;e+=1
    return e


def factors(n):
    n=abs(n);out=set();p=2
    while p*p<=n:
        if n%p==0:
            out.add(p)
            while n%p==0:n//=p
        p+=1
    if n>1:out.add(n)
    return out


def ordered_factors(n,t):
    if t==0:
        if n==1:yield ()
        return
    for g in range(2,n+1):
        if n%g==0:
            for tail in ordered_factors(n//g,t-1):yield (g,)+tail


def model(row,R,gaps_words):
    L=R-row['D']-1
    if L<0 or L>=row['numerator']:return None
    # n is the final reset modulus. Input at the first add is 1.
    ops=[]
    for gs in gaps_words:ops.extend((1,)+tuple(gs))
    ops.append(1)
    first_distance=len(ops)+L
    v,w,A=0,1,1
    edges=[];primes=set()
    for i,g in enumerate(ops):
        d=first_distance-i
        det=w+v*d
        if det==0:return None
        primes|=factors(det)|factors(A*g)
        edges.append((d,v,w,A,g))
        if g==1:v,w=v+A,w+A*(R-d)
        else:A*=g
    s=Fraction(v,A)
    assert w==0 and s==Fraction(row['numerator'],row['denominator'])
    primes|=factors(s.numerator)|factors(s.denominator)
    for j in range(1,L+1):primes|=factors(j)
    return L,s,edges,sorted(primes)


def root_balls(p,H,forms):
    # Partition Z_p until every linear form has a fixed valuation or valuation >=H.
    def walk(r,M,e):
        vv=[];unknown=False
        for v,w in forms:
            f=valuation(v*r+w,p,H)
            if f<min(H,e+valuation(v,p,H)):
                vv.append(f)
            elif e+valuation(v,p,H)>=H:
                vv.append(H)
            else:
                unknown=True;break
        if not unknown:
            yield r,M,vv
            return
        for digit in range(p):yield from walk(r+digit*M,M*p,e+1)
    yield from walk(0,1,0)


def check_partition(p,H,forms,balls):
    seen=set();mass=Fraction(0)
    for r,M,vals in sorted(balls,key=lambda x:x[1]):
        e=0;z=M
        while z>1:
            assert z%p==0
            z//=p;e+=1
        assert 0<=r<M and len(vals)==len(forms)
        N=M
        while N:
            assert (r%N,N) not in seen
            N//=p
        seen.add((r,M));mass+=Fraction(1,M)
        for (v,w),val in zip(forms,vals):
            at_base=valuation(v*r+w,p,H)
            if val<H:
                assert val==at_base and val<e+valuation(v,p,H)
            else:
                assert val==H and at_base==H and e+valuation(v,p,H)>=H
    assert mass==1
    STATS['partitions']+=1;STATS['balls']+=len(balls)


def local_choices(p,L,s,edges):
    eQ=valuation(s.denominator,p,10000);eU=valuation(s.numerator,p,10000)
    H=max([eQ+sum(valuation(j,p,10000) for j in range(1,L+1))+eU+2]+[valuation(A*g,p,10000)+1 for d,v,w,A,g in edges])
    forms=[(1,0)]+[(1,-j) for j in range(1,L+1)]
    for d,v,w,A,g in edges:forms.extend([(v,w),(1,-d)])
    choices={}
    balls=list(root_balls(p,H,forms))
    check_partition(p,H,forms,balls)
    for r,M,vals in balls:
        good=True
        for i,(d,v,w,A,g) in enumerate(edges):
            value_exp=vals[1+L+2*i]-valuation(A,p,H)
            index_exp=vals[1+L+2*i+1]
            if value_exp<0 or min(value_exp,index_exp)!=valuation(g,p,H):good=False;break
        if not good or vals[0]<eQ:continue
        input_exp=vals[0]+eU-eQ
        removed=mask=0
        for j in range(L,0,-1):
            ge=min(input_exp,vals[j]);input_exp-=ge;removed+=ge
            if ge:mask|=1<<(j-1)
        out_exp=max(eU-removed,0)
        choices.setdefault((mask,out_exp),(r,M))
    return choices


def maximal_patterns(choices):
    # Keep one representative for each maximal coverage, sufficient for existence.
    masks=sorted(set(mask for mask,e in choices),key=lambda n:bin(n).count("1"),reverse=True)
    keep=[]
    for m in masks:
        if not any((m|u)==u for u in keep):keep.append(m)
    return keep


def possible(model_data):
    L,s,edges,primes=model_data
    alternatives=[]
    for p in primes:
        ch=local_choices(p,L,s,edges)
        if not ch:return False
        alternatives.append((p,ch,maximal_patterns(ch)))
    alternatives.sort(key=lambda t:len(t[2]))
    full=(1<<L)-1
    union=[0]*(len(alternatives)+1)
    for i in range(len(alternatives)-1,-1,-1):
        union[i]=union[i+1]
        for mask in alternatives[i][2]:union[i]|=mask
    def solve(i,mask,selection):
        if (mask|union[i])!=full:return None
        if i==len(alternatives):return selection if mask==full else None
        p,ch,mm=alternatives[i]
        for m in mm:
            key=next(key for key in ch if key[0]==m)
            r,M=ch[key]
            z=solve(i+1,mask|m,selection+[(p,m,key[1],r,M)])
            if z is not None:return z
        return None
    return solve(0,0,[])


if __name__=='__main__':
    rows=json.loads(Path(__file__).with_name('parameters-4.json').read_text())
    survivors=[];tested=0
    for i,row in enumerate(rows):
        tuples=list(product(*(list(ordered_factors(g,t)) for g,t in zip(row['products'],row['gaps']))))
        for R in range(4,row['numerator']+row['D']+1):
            for gs in tuples:
                m=model(row,R,gs)
                if m is None:continue
                tested+=1
                z=possible(m)
                if z is not None and z is not False:
                    survivors.append(dict(row=i,R=R,words=gs,L=m[0],choices=z))
        print('row',i,'tested',tested,'survivors',len(survivors),flush=True)
    Path(__file__).with_name('survivors-4.json').write_text(json.dumps(survivors,indent=2)+'\n')
    print('FINAL',tested,len(survivors),sorted(set(s['R'] for s in survivors)),STATS,flush=True)
    Path(__file__).with_name('mask-stats.json').write_text(json.dumps(dict(tested=tested,survivors=len(survivors),**STATS),indent=2)+'\n')
