"""Exact counts of EF patterns before the first density witness."""
from collections import Counter
from fractions import Fraction as Q
import re
from edcheck import brute, res, step, even4
from sieve import sieve

def orbit(n,k):
    w=''
    for i in range(k):
        w+=str(n%2)
        n=step(n)
    return w,n

def direct(n,k):
    w,_=orbit(n,k)
    s=0
    for i,t in enumerate(w):
        if s<=7 and re.match('1{4,}00',w[i:]):return 'hit'
        s+=10 if t=='1' else -17
        if s<=0:return 'win'
    return 'open'

def count(K):
    states=Counter({(0,0):1})
    hits=wins=0
    for j in range(1,K+1):
        nexts=Counter()
        hits*=2
        wins*=2
        for (s,p),a in states.items():
            if p==6:
                if j==10:hits+=a*(1+int(s>17))
                else:
                    nexts[s+10,6]+=a
                    if s>17:nexts[s-17,6]+=a
                continue
            u=1 if s<=7 else min(4,p+1) if 1<=p<=4 else 0
            nexts[s+10,u]+=a
            if p==5:
                assert s>17
                if j>=10:hits+=a
                else:nexts[s-17,6]+=a
            elif s<=17:
                if j>10:wins+=a
            else:
                nexts[s-17,5 if p==4 else 0]+=a
        states=nexts
        if j>=10:
            b=sum(states.values())
            assert hits+wins+b==64*2**(j-10)
            yield j,Counter(hit=hits,win=wins,open=b)


def subtract(K):
    # Count by the last complete suffix 1^r00, without pattern states.
    # No earlier such suffix can end strictly inside it.
    safe=Counter({0:1})
    low=[]
    hit=Counter()
    total=0
    def advance(c):
        d=Counter()
        for s,a in c.items():
            d[s+10]+=a
            if s>17:d[s-17]+=a
        return d
    for j in range(1,K+1):
        low.append([(s,a) for s,a in safe.items() if s<=7 and a])
        safe=advance(safe)
        if j<=10:hit=advance(hit)
        total*=2
        for r in range(4,j-1):
            for s,a in low[j-r-2]:
                v=s+10*r-34
                safe[v]-=a
                assert safe[v]>=0
                if j<=10:hit[v]+=a
                else:total+=a
        if j==10:total=sum(hit.values())
        if j>=10:yield j,total,sum(safe.values())

if __name__=='__main__':
    covered,_=sieve(18)
    assert covered==brute(18)
    f=sum(Q(27,10*3**j) for n,j in covered)
    assert f==Q(4757,98415)
    assert all(any(n%3**j==a and j<=5 for a,j in covered) for n in (10,91))
    b0=Q(13,64)
    print('initial combined',f+(1-f)*b0,float(f+(1-f)*b0))
    tests=0
    for x in range(15,1000000,16):
        yes,r=even4(x)
        assert yes==(pow(3,r,4)*((x+1)>>r)%4==1)
        if not yes:continue
        m=(3*x-1)//4
        w,z=orbit(x,r+2)
        w2,z2=orbit(m,r)
        assert m%3==2 and m<x and z==z2
        assert w=='1'*r+'00' and w2=='1'*(r-2)+'01'
        tests+=1
    print('meeting checks',tests)
    for (k,c),(j,a,b) in zip(count(1024),subtract(1024),strict=True):
        assert (k,c["hit"],c["open"])==(j,a,b)
        if k in (10,16,20):
            assert c==Counter(direct(n,k) for a in res for n in range(a,2**k,1024))
        if k in (10,16,20,32,64,128,256,512,1024):
            t=sum(c.values())
            lo=Q(c['hit'],t)
            hi=lo+Q(c['open'],t)
            l=f+(1-f)*lo
            h=f+(1-f)*hi
            if k<=20:print(k,c)
            print(k,'binary',float(lo),float(hi),'combined',float(l),float(h))
    den=10**12
    print('outward bounds with denominator',den,int(l*den),-((-h*den)//1))
    print('EE example',even4(12164095))
