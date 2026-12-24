"""Exact union through a common time, then a certified upper bound without time cutoff."""
from fractions import Fraction as Q
from math import comb
from collections import Counter
from functools import lru_cache

def endings(h,b,M):
    d=h+b
    def rec(x,i,s,need,w):
        if i==d:
            yield x,s,need,w
            return
        if x%3==0:return
        for e in range(M-s+1):
            v,r=divmod(2**(e+1)*x-1,3)
            if r:continue
            yield from rec(v,i+1,s+e,max(1,need+17*e-10),'1'+'0'*e+w)
    yield from rec(1+4*b,0,0,27 if b else 1,'')

def prefix_dp(P):
    rows=[[1]]
    for p in range(1,P+1):
        a=[]
        prev=rows[-1]
        for e in range((10*p-1)//17+1):
            a.append((prev[e] if e<len(prev) else 0)+(a[-1] if a else 0))
        rows.append(a)
    return rows


def tail(h,b,J,K=420,M=28):
    d=h+b
    assert J<=K
    A=Counter((s,z) for _,s,z,_ in endings(h,b,M))
    dp=prefix_dp(K-d)
    num=Q(0)
    for c in range(d+1,K+1):
        p=c-d
        maxE=(10*c-(27 if b else 1))//17
        while 3**c<=3**b*2**(c+maxE):maxE-=1
        total=0
        for e,n in enumerate(dp[p]):
            u=maxE-e
            if u<0:break
            score=10*p-17*e
            v=J-c-e
            total+=n*sum(r for (s,z),r in A.items() if v<s<=u and score>=z)
            if u>max(M,v):
                total+=n*(comb(u+d,d)-comb(max(M,v)+d,d))
        num+=Q(total,3**p)
    q=Q(19,20)
    assert q**17>(Q(8,15))**17*Q(8,3)**10
    return num+3**d*q**(K+1)/(1-q)

def prefix(K,l=0,c=0,a=0):
    if l:yield l,c,a
    if l==K:return
    yield from prefix(K,l+1,c+1,3*a+2**l)
    if 27*c>17*(l+1):yield from prefix(K,l+1,c,a)
def exact(h,b,J):
    d=h+b
    classes=set()
    for x,s,z,_ in endings(h,b,J-d-1):
        if J-d-s<1:continue
        for l,p,a in prefix(J-d-s):
            k=l+d+s
            if 27*p-17*l<z or 3**(p+d)<=3**b*2**k:continue
            base=2**l*x-a
            t=(-base*pow(2**k,-1,3**p))%3**p
            if t%3==0:continue
            m,rem=divmod(base+2**k*t,3**p)
            assert rem==0
            for i in range(3):
                if (m+2**k*i)%3:
                    classes.add((t+i*3**p,p+1))
    return canon(classes)
def canon(S):
    out=set()
    for v,j in sorted(S,key=lambda a:a[1]):
        if not any((v%3**k,k) in out for k in range(1,j)):out.add((v,j))
    return out
def weight(S):
    return sum((Q(n,2*3**(j-1)) for j,n in Counter(k for x,k in S).items()),Q(0))

def report(h,J):
    A=exact(h,0,J)
    B=exact(h,1,J)
    U=canon(A|B)
    a,b,u=map(weight,(A,B,U))
    x=tail(h,0,J)
    y=tail(h,1,J)
    print(h,J,len(A),len(B),len(U),flush=True)
    for key,v in zip(['A','B','intersection','union','tailA','tailB','total upper'],[a,b,a+b-u,u,x,y,u+x+y]):
        print(key, v if key in ['A','B','intersection','union'] else 'bound', float(v),-((-10**9*v)//1),flush=True)
if __name__=='__main__':
    for h in (3,4,5):report(h,28)
