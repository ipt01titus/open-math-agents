"""Forward enumeration through 28 steps. Cross-check all six sets and both tails."""
from eicount import exact,tail,canon,weight,endings
from fractions import Fraction as Q
from collections import Counter
from math import comb
from sieve import A
from efcheck import count

def forward(J):
    sets=[set(),set()]
    def visit(m,x,k,c):
        if k:
            P=3**c
            for b in (0,1):
                if 27*c-17*k<(27 if b else 1) or P<=3**b*2**k:continue
                if b and x%3!=2:continue
                for j in range(3**max(1,3+b-c)):
                    if (m+2**k*j)%3==0:continue
                    y=x+P*j
                    n=(y-2*b)//3**b
                    if n%27 in A:sets[b].add((n%3**max(c-b+1,3),max(c-b+1,3)))
        if k==J:return
        for i in range(2):
            z=x+i*3**c
            if 27*(c+z%2)>17*(k+1):
                visit(m+i*2**k,(3*z+1)//2 if z%2 else z//2,k+1,c+z%2)
    visit(0,0,0,0)
    return list(map(canon,sets))

def restrict(S,h):
    out=set()
    for x,k in S:
        if (x-1)%3**min(h,k):continue
        if k<=h:out.update([(1,1),(2,1)])
        elif (x-1)//3**h%3:out.add(((x-1)//3**h,k-h))
    return canon(out)
def equal(S,R):
    return weight(S)==weight(R)==weight(canon(S|R))
def rel(S):
    return sum(Q(27*n,10*3**j) for j,n in Counter(k for x,k in S).items())
def audit(h,b,J=28,K=420,M=28):
    # Reconstruct suffixes by odd positions, rather than inverse recursion.
    from itertools import combinations
    d=h+b
    blocks=Counter()
    for s in range(M+1):
        for rest in combinations(range(1,d+s),d-1):
            pos=(0,)+rest
            a=sum(3**(d-i-1)*2**v for i,v in enumerate(pos))
            if (2**(d+s)*(1+4*b)-a)%3**d:continue
            req=max([1, (27 if b else 1)-10*d+17*s]+
                    [1+17*(v-i)-10*i for i,v in enumerate(pos)])
            blocks[s,req]+=1
    assert blocks==Counter((s,z) for _,s,z,_ in endings(h,b,M))
    # For each prefix odds count, sum by allowed interval of even counts.
    for s in range(M+1,10*K//17+1):
        blocks[s,1]=comb(s+d-1,d-1)
    row=[1]
    result=Q(0)
    for p in range(1,K-d+1):
        c=p+d
        sums=[0]
        v=0
        for e in range((10*p-1)//17+1):
            if e<len(row):v+=row[e]
            sums.append(sums[-1]+v)
        row=[y-x for x,y in zip(sums,sums[1:])]
        lim=min((10*c-(27 if b else 1))//17,(3**(c-b)).bit_length()-1-c)
        n=0
        for (s,r),num in blocks.items():
            l=max(0,J+1-c-s)
            u=min((10*p-r)//17,lim-s)
            if l<=u:n+=(sums[u+1]-sums[l])*num
        result+=Q(n,3**p)
    assert result+3**d*20*Q(19,20)**(K+1)==tail(h,b,J)

if __name__=='__main__':
    A0,B0=forward(28)
    U=canon(A0|B0)
    print('H',len(A0),len(B0),len(U),rel(A0),rel(B0),rel(U),float(rel(U)))
    k,v=list(count(1024))[-1]
    f=rel(U)
    for i in [v['hit'],v['hit']+v['open']]:
        print('with EF',int(10**12*(f+(1-f)*Q(i,sum(v.values())))))
    from ehcheck import add,base
    S=set(base)
    for i in range(6):add(S,i,22)
    extra={(x,j) for x,j in S if not any((x%3**k,k) in U for k in range(3,j+1))}
    complete=canon(U|extra)
    f=rel(complete)
    lo=f+(1-f)*Q(v['hit'],sum(v.values()))
    hi=lo+(1-f)*Q(v['open'],sum(v.values()))
    assert 0<=hi-lo<Q(1,10**15)
    print('cumulative with EH',len(complete),f,int(10**12*lo),-((-10**12*hi)//1))
    for h in (3,4,5):
        for b,S in enumerate((A0,B0)):
            audit(h,b)
            u=restrict(S,h)
            assert equal(u,exact(h,b,28))
            print(h,b,weight(u),flush=True)
