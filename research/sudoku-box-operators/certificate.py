"""Verify joint profile caps and an antichain dual using exact rational arithmetic."""
from collections import Counter, defaultdict
from fractions import Fraction
from functools import lru_cache
from math import comb
from pathlib import Path
import sys

GRIDS=6670903752021072936960
DEN=10**11
SHAPES=[(a,b,c) for c in range(28) for b in range(c+1) for a in range(b+1)]


@lru_cache(None)
def starts_at(b):
    return {0}|{b-d for d in (1,2,3,4,5,6,7,8,10,12,16) if d<=b}


def read_system(work):
    rhs={}
    with (work/'ranks.txt').open() as stream:
        for line in stream:
            kind,i,j,k,v=line.split()
            rhs[kind,int(i),int(j),int(k)]=int(v)
    caps={}
    sums=Counter()
    with (work/'spectral.joint.plain').open() as stream:
        for line in stream:
            a,b,v=map(int,line.split())
            assert sum(SHAPES[a])==sum(SHAPES[b])
            caps[a,b]=v*GRIDS
            sums[a]+=v
    for (a,b),v in caps.items(): assert caps[b,a]==v
    with (work/'matrix.txt.margins').open() as stream:
        for idx,line in enumerate(stream):
            a,b,c,v=map(int,line.split())
            assert SHAPES[idx]==(a,b,c) and sums[idx]==v
    spectral={}
    with (work/'spectral.joint').open() as stream:
        for line in stream:
            a,b,v=map(int,line.split())
            spectral[a,b]=v*GRIDS
            assert spectral[a,b]<=caps[a,b]
    assert set(spectral)==set(caps) and all(spectral[b,a]==v for (a,b),v in spectral.items())
    caps=spectral
    edge_data={}
    for line in (work/'spectral.joint.edges').read_text().splitlines():
        i,j,k,v=map(int,line.split())
        edge_data[i,j,k]=v*GRIDS
    point_data=Counter()
    for (a,b),v in caps.items():
        sh=SHAPES[a]
        for n in range(3):
            i,j=sh[:n]+sh[n+1:]
            point_data[i,j,sh[n]]+=v
    # In a D-dimensional chain, normalize all constraints to the endpoint rank.
    # The terms in each pair correspond to horizontal-only and two-direction
    # survivors. Each includes its own endpoint count and first-exit budget.
    def windows(dimension,b,starts,monotone,H,V,edgeH,edgeV):
        h,v=Fraction(H),Fraction(V)
        result={}
        for l in range(b-1,-1,-1):
            factor=Fraction(comb(dimension,b),(dimension-l)*comb(dimension,l))
            h+=edgeH[l]*factor
            v+=edgeV[l]*factor
            if l in starts:
                result[l]=min(monotone,h,v)
        return result
    h54=Counter();v54=Counter();u54=Counter();loss54=Counter();joint54=Counter()
    h81=Counter();v81=Counter();u81=Counter();loss81=Counter();joint81=Counter()
    for i in range(28):
        for j in range(i,28):
            h=[rhs['exits',i,j,n] for n in range(28)]
            v=[edge_data[i,j,n] for n in range(28)]
            for n in range(28):
                point=rhs['point',i,j,n];both=point_data[i,j,n]
                h54[n,i+j]+=point;v54[n,i+j]+=both
                u54[n,i+j]+=rhs['twoend',i,j,n]
                h81[n+i+j]+=point;v81[n+i+j]+=both
                u81[n+i+j]+=rhs['allend',i,j,n]
                for frozen,other in [(i,j),(j,i)]:
                    loss54[frozen,other+n]+=h[n];joint54[frozen,other+n]+=v[n]
                loss81[i+j+n]+=h[n];joint81[i+j+n]+=v[n]
            for b in range(1,22):
                starts=starts_at(b)
                chain=rhs['chain',i,j,b]
                for l,val in windows(27,b,starts,chain,rhs['point',i,j,b],
                                     point_data[i,j,b],h,v).items():
                    if val<chain: rhs['window',i,j,28*b+l]=val
    for i in range(28):
        h=[loss54[i,n] for n in range(55)]
        v=[joint54[i,n] for n in range(55)]
        for b in range(1,41):
            starts=starts_at(b)
            for l,val in windows(54,b,starts,u54[i,b],h54[i,b],v54[i,b],h,v).items():
                rhs['double',i,0,55*b+l]=val
    for n in range(82): joint81[n]=min(joint81[n],2*loss81[n])
    for b in range(1,58):
        starts=starts_at(b)
        for l,val in windows(81,b,starts,Fraction(u81[b],3),Fraction(h81[b],3),
                             Fraction(v81[b],3),loss81,joint81).items():
            rhs['global',0,0,82*b+l]=val
    return rhs,caps


@lru_cache(None)
def column(shape):
    result=[]
    for n,multi in Counter(shape).items():
        other=list(shape)
        other.remove(n)
        i,j=other
        result.append((('point',i,j,n),multi))
        for b in range(n,28):
            coeff=Fraction(multi*comb(27,b),comb(27,n))
            result.append((('chain',i,j,b),coeff))
            if b<=21:
                for l in starts_at(b):
                    if 0<=l<=n and l<b:
                        result.append((('window',i,j,28*b+l),coeff))
    for i,multi in Counter(shape).items():
        n=sum(shape)-i
        for b in range(max(n,1),41):
            coeff=Fraction(multi*comb(54,b),comb(54,n))
            for l in starts_at(b):
                if 0<=l<=n and l<b:
                    result.append((('double',i,0,55*b+l),coeff))
    n=sum(shape)
    for b in range(max(n,1),58):
        for l in starts_at(b):
            if 0<=l<=n and l<b:
                result.append((('global',0,0,82*b+l),Fraction(comb(81,b),comb(81,n))))
    return result


def bound(interval,rhs,caps,dual):
    assert all(v>=0 and r in rhs for r,v in dual.items())
    lo,hi=interval
    cost=sum(Fraction(rhs[r])*v for r,v in dual.items())
    coverage={a:sum((dual.get(r,0)*x for r,x in column(shape)),Fraction())
              for a,shape in enumerate(SHAPES) if lo<=sum(shape)<=hi}
    for (a,b),cap in caps.items():
        if a in coverage:
            cost+=cap*max(0,1-(coverage[a]+coverage[b])/2)
    return cost.numerator//cost.denominator


if __name__=='__main__':
    rhs,caps=read_system(Path(sys.argv[1]))
    cert=defaultdict(dict)
    for line in Path(sys.argv[2]).read_text().splitlines():
        lo,hi,kind,i,j,k,v=line.split()
        cert[int(lo),int(hi)][kind,int(i),int(j),int(k)]=Fraction(int(v),DEN)
    for interval,dual in cert.items():
        print('certified',*interval,bound(interval,rhs,caps,dual))
