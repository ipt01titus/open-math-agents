"""Exact counts for sections 6.13-6.15. Run with Python 3.12 from this directory."""
from fractions import Fraction as Q
from math import comb
from itertools import combinations
from collections import Counter
from edcheck import brute
from sieve import sieve
from efcheck import count

def choices(h,K):
    d=h+1
    def rec(x,i,E,w):
        if i==d:
            if x%3==2:return
            L=1
            s=0
            for b in w:
                s+=10 if b=='1' else -17
                L=max(L,(-s)//10+1)
            L=max(L,(36-s)//10)
            while 3**(L+d)<=3*2**(L+d+E):L+=1
            t=(-(x+1)*pow(2**(d+E),-1,3**L))%3**L
            assert t%3
            V=x+2**(d+E)*t
            m=2**L*((V+1)//3**L)-1
            for j in range(3):
                if (m+2**(L+d+E)*j)%3:
                    yield t+j*3**L,L+1,E,'1'*L+w
            return
        if x%3==0:return
        for e in range(K-E+1):
            v,b=divmod(2**(e+1)*x-1,3)
            if not b:yield from rec(v,i+1,E+e,'1'+'0'*e+w)
    yield from rec(5,0,0,'')
def canon(S):
    out=set()
    for x,k in sorted(S,key=lambda a:a[1]):
        if not any((x%3**j,j) in out for j in range(1,k)):out.add((x,k))
    return out
def weight(S):return sum((Q(1,2*3**(k-1)) for x,k in S),Q(0))
def filtered(h):
    ed,_=sieve(18)
    def sub(y,k):
        if (y-1)%3**min(k,h):return
        if k<=h:yield from [(1,1),(2,1)]
        elif (y-1)//3**h%3:yield (y-1)//3**h,k-h
    return canon(a for x,k in ed|{(136,8),(4510,8)} for a in sub(x,k))

def layers(h,maxE):
    out=Counter()
    def rec(x,i,E):
        if i==h+1:
            out[E]+=1
            return
        if x%3==0:return
        for e in range(maxE-E+1):
            v,b=divmod(2**(e+1)*x-1,3)
            if not b:rec(v,i+1,E+e)
    rec(5,0,0)
    return out
def cap(h,K=350):
 d=h+1
 R=layers(h,28)
 for e in range(29,(10*K-27)//17+1):R[e]=comb(e+d-1,d-1)
 x=Q(3,8)
 q=Q(19,20)
 assert q**17>(1/(3*(1-x)))**17/x**10
 a=Q(0)
 for c in range(d,K+1):
    B=(10*c-27)//17
    a+=Q(sum(R[e]*comb(c-d+B-e,c-d) for e in range(B+1)),3**(c-d))
 return a+3**d*q**(K+1)/(1-q)

B,_=sieve(18)
B|={(136,8),(4510,8)}
base=canon(B)
def add(S,h,K):
 for x,k,E,w in choices(h,K):
    n=1+3**h*x
    if n%9 in (1,5,7) or n%27==4:
        S.add((n,k+h))
def rel(S):
 return sum(Q(27,10*3**k) for x,k in S)

def forward(h):
    # Independent forward affine numerator, odds at positions pos.
    d=h+1
    R=Counter()
    rules=set()
    for E in range(29):
        k=E+d
        for tail in combinations(range(1,k),d-1):
            pos=(0,)+tail
            b=sum(2**j*3**(d-i-1) for i,j in enumerate(pos))
            v,rem=divmod(5*2**k-b,3**d)
            if rem:continue
            R[E]+=1
            if E>22:continue
            for L in range(1,60):
                if 10*(d+L)<17*E+27 or 3**(L+d)<=3*2**(L+k):continue
                if any(10*(L+i)<=17*(j-i) for i,j in enumerate(pos)):continue
                break
            else:raise AssertionError
            # 2^(k+L) (5+3^d t) = 3^(d+L)m + 3^d(3^L-2^L)+2^L b
            a=5*2**(k+L)-3**d*(3**L-2**L)-2**L*b
            assert a%3**d==0
            t=(-a//3**d * pow(2**(k+L),-1,3**L))%3**L
            if not t%3:continue
            for j in range(3):
                u=t+j*3**L
                m,rem=divmod(a//3**d+2**(k+L)*u,3**L)
                assert not rem
                if m%3:
                    n=1+3**h*u
                    if m>=n:
                        jump=3**(L+1+h)-3*2**(k+L)
                        f=(m-n)//jump+1
                        m+=f*3*2**(k+L)
                        n+=f*3**(L+1+h)
                    assert 0<m<n
                    s=0
                    for i in range(L+k):
                        assert bool(m%2)==(i<L or i-L in pos)
                        s+=10 if m%2 else -17
                        m=(3*m+1)//2 if m%2 else m//2
                        assert s>0
                    assert m==3*n+2 and s>=27
                    rules.add((u,L+1))
    return R,rules

def bounds(q,b,d):
    return int(q*10**d),-((-b*10**d)//1)

def check():
    assert sieve(18)[0]==brute(18)
    for h in range(6):
        d=h+1
        R,rules=forward(h)
        assert R==layers(h,28)
        a=list(choices(h,22))
        assert rules=={(x,k) for x,k,_,_ in a}
        if h<3:continue
        S=canon(rules)
        B=filtered(h)
        # One residue per word before the final coprimality test.
        L0=(17*23+36)//10-d
        tail=Q(comb(23+d-1,d-1),3**L0)/(1-Q(23+d,72))
        u=weight(S)
        diff=weight(canon(S|B))-weight(B)
        print('h, disjoint, total interval, additional interval (1e-12)',h,len(S),
            bounds(u,u+tail,12),bounds(diff,diff+tail,12))
        upper=cap(h,420)
        assert upper<{3:Q(19703,100000),4:Q(11235,100000),5:Q(2080,100000)}[h]
        print('general upper in millionths',-((-upper*10**6)//1))
    S=set(base)
    for h in range(6):add(S,h,22)
    S=canon(S)
    f=rel(S)
    k,v=list(count(1024))[-1]
    lo=f+(1-f)*Q(v['hit'],sum(v.values()))
    hi=lo+(1-f)*Q(v['open'],sum(v.values()))
    print('combined',len(S),f,bounds(lo,hi,12))

def independent_test(N):
    from ehfixed import certificate
    marked=set()
    for m in range(1,N):
        if not m%3:continue
        x=m
        score=odds=length=0
        lead=((m+1)&-(m+1)).bit_length()-1
        while length==0 or score>0:
            length+=1
            assert length<=500
            odds+=x%2
            score+=10 if x%2 else -17
            x=(3*x+1)//2 if x%2 else x//2
            if score<27 or x%3!=2:continue
            n=x//3
            if not m<n<=N:continue
            d=1
            t=n-1
            while t%3==0:t//=3;d+=1
            if 1<=odds-d<lead:marked.add(n)
    assert marked=={n for n in range(2,N+1) if certificate(n)}
    print('independent forward/reverse check',N,len(marked))

if __name__=='__main__':
    check()
    independent_test(20000)
