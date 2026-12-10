"""Finite return obstruction for at most four additions after a reset to 1."""
from collections import deque
from math import lcm,isqrt
from pathlib import Path
import json


def longest_chain(modulus,types):
    edges=[set() for _ in range(modulus)]
    for n in range(modulus):
        for gap,predicate in types:
            end=(n+gap)%modulus
            if predicate(end):edges[n].add(end)
    indeg=[0]*modulus
    for row in edges:
        for v in row:indeg[v]+=1
    q=deque(i for i,d in enumerate(indeg) if d==0)
    distance=[0]*modulus;processed=0
    while q:
        u=q.popleft();processed+=1
        for v in edges[u]:
            distance[v]=max(distance[v],distance[u]+1)
            indeg[v]-=1
            if indeg[v]==0:q.append(v)
    assert processed==modulus
    return max(distance)


def verify():
    # These use necessary congruences only, so the graphs contain every
    # possible actual transition in the short-excursion classes.
    w=Path(__file__).parent
    rows=json.loads((w/'parameters-4.json').read_text())
    survivors=json.loads((w/'survivors-4.json').read_text())
    necessary={}
    for R in (4,6,8):necessary[R]=[(R+4,7)]
    for z in survivors:
        row=rows[z['row']]
        p=row['numerator']
        assert p>=2 and all(p%d for d in range(2,isqrt(p)+1))
        delta=4+sum(row['gaps'])+z['L']+1
        necessary.setdefault(z['R'],[]).append((delta,p))
    assert set(necessary)=={4,6,7,8,12,24,36}
    data={}
    for R,patterns in necessary.items():
        M=2 if R==4 else 1
        tt=[]
        for delta,p in patterns:
            M=lcm(M,p)
            tt.append((delta,lambda n,p=p,R=R:n%p==1 and (R!=4 or n%2==0)))
        data[R]=(M,tt)
    for R,(M,tt) in data.items():
        bound=longest_chain(M,tt)
        assert bound<=2
        print(R,'maximum consecutive short excursions',bound)
    print('All remaining offsets have no excursion from 1 with at most four additions.')
    print('Within three reset excursions after a reset to 1, one has at least five additions.')

if __name__=='__main__':
    if not __debug__:raise SystemExit('Run without -O')
    verify()
