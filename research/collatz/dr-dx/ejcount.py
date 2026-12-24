"""EJ. Combine moving intersections with EI/EH and EF. Integers only."""
from move import *
from collections import Counter
from eiverify import forward,rel
from ehcheck import base,add
from efcheck import count
from bisect import bisect_left
from itertools import accumulate

def old():
    a,b=forward(28)
    u=canon(a|b)
    s=set(base)
    for h in range(6):add(s,h,22)
    return canon(u|s)

def rev(x,j):
    t=0
    for _ in range(j):
        x,r=divmod(x,3)
        t=t*3+r
    return t

def index(U,J):
    # A cylinder becomes a half-open interval after reversing its digits.
    a=sorted((rev(x,k)*3**(J-k),3**(J-k)) for x,k in U)
    left=[x for x,w in a]
    right=[x+w for x,w in a]
    assert all(r<=l for r,l in zip(right,left[1:]))
    sums=list(accumulate((w for x,w in a),initial=0))
    def below(t):
        i=bisect_left(left,t)
        return sums[i]-max(0,right[i-1]-t) if i else 0
    def free(S):
        extra=0
        for x,k in S:
            w=3**(J-k)
            t=rev(x,k)*w
            extra+=w-below(t+w)+below(t)
        return extra
    return free

def state(n):
    s=p=0
    for i in range(12):
        if n%2:
            p=1 if s<=7 else min(4,p+1) if 1<=p<=4 else 0
            s+=10
            n=(3*n+1)//2
        else:
            if p==5:return 'hit'
            p=5 if p==4 else 0
            s-=17
            n//=2
            if s<=0:return 'win'
    return s,p

def calc(weights,K=1024):
    a=Counter()
    for n,w in weights.items():a[state(n)]+=w
    hit=a.pop('hit',0)
    win=a.pop('win',0)
    for _ in range(12,K):
        b=Counter()
        hit*=2
        win*=2
        for (s,p),w in a.items():
            b[s+10,1 if s<=7 else min(4,p+1) if 1<=p<=4 else 0]+=w
            if p==5:hit+=w
            elif s<=17:win+=w
            else:b[s-17,5 if p==4 else 0]+=w
        a=b
    assert win+hit+sum(a.values())==sum(weights.values())*2**(K-12)
    return hit,win,sum(a.values())
def run(K=16):
    U=old()
    J=max(K+1,max(k for x,k in U))
    tot=10*3**(J-3)
    free=index(U,J)
    z=free([(x,3) for x in A])
    assert Q(tot-z,tot)==rel(U)==Q(224572253943591464,2251419529454986815)
    print('baseline',len(U),J,z,tot,flush=True)
    r=roots()
    e=list(count(1024))[-1][1]
    assert calc(dict.fromkeys(r,1))==(e['hit'],e['win'],e['open'])
    a={n:free(classes(n,K)) for n in r}
    print('extra by residual weight',Counter(a.values()),flush=True)
    den=256*2**1012*tot
    x,y,v=calc(a)
    for name,p in [('before',den-z*(e['win']+e['open'])),('added',y),('combined',den-z*(e['win']+e['open'])+y)]:
        print(name,p*10**12//den, -(-(p+z*e['open'])*10**12//den))
    print('exclusive complete',sum(state(n)!='hit' and a[n]==z for n in r))
if __name__=='__main__':run()
