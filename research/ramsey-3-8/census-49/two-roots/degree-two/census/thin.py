from functools import reduce, lru_cache
from operator import and_
from emit import posmask,indices
@lru_cache(None)
def axes(n):
    pos=[posmask(n,i) for i in range(n)]
    top=(1<<(1<<n))-1
    return top,pos,[top^p for p in pos]
@lru_cache(None)
def present(n,m):
    top,pos,_=axes(n)
    return reduce(and_,(pos[i] for i in indices(m)), top)
@lru_cache(None)
def absent(n,m):
    top,_,neg=axes(n)
    return reduce(and_,(neg[i] for i in indices(m)), top)
def shrink(n,q,edges,sets,images):
    # All extensions have the root bit. Already appended neighbours share an edge with the root.
    full,pos,neg=axes(q)
    # Here we encode only the q freely chosen seed bits while choosing the witnesses.
    # The Lean checker still verifies literal coverage of all 2^n full neighbourhoods.
    remaining=full
    for m,_,_ in images:remaining &= ~(1<<(m>>1))
    efix=[1|(1<<i) for i in range(q+1,n)]
    univ=(1<<q)-1
    outE=efix[:];outS=[]
    opts=[]
    for e in edges:
        if e>>(q+1) or e&1:continue
        opts.append((present(q,e>>1),outE,e))
    for s in sets:
        if s&1:continue
        opts.append((absent(q,(s>>1)&univ),outS,s))
    while remaining:
        nextopts=[];best=-1
        for mask,lst,s in opts:
            v=remaining&mask
            if not v:continue
            cnt=v.bit_count() if hasattr(int,'bit_count') else bin(v).count('1')
            if cnt>best:win=(mask,lst,s);best=cnt
            nextopts.append((v,lst,s))
        if best<1:raise AssertionError('missing a mask')
        mask,lst,s=win;lst.append(s);remaining &= ~mask;opts=nextopts
    return outE,outS,images
