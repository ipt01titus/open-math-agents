"""First events in H. Binary event counts are exact. F is the residual fraction from EJ."""
from collections import defaultdict
from functools import lru_cache
from fractions import Fraction as Q
F=Q(1997731781961220309,2251419529454986815)

from sieve import paths
def table(D):
    # For every target residue find the largest strict score threshold.
    cap=[0]*729
    for k,d,b,v in paths(end=7):
        if not (d<k and d<=D and v.endswith("1")):continue
        for x in range(729):
            m,a=divmod(2**k*x-b,3**d)
            if a==0 and m%3:cap[x]=max(cap[x],27*d-17*k-1)
    return cap
caps=[table(d) for d in range(6)]
def dp(K,N,upper=False,legacy=False,with_mix=False):
    assert K==5 or not with_mix
    mod=3**(K+1)
    inv=(mod+1)//2
    @lru_cache(None)
    def step(p,x):
        return ((3*x+1)*inv%mod,x*inv%mod)
    @lru_cache(None)
    def test(s,x):
        r=(s+9)//10
        if r>K:return upper and (x+1)%mod==0
        if legacy and s==10:return False
        t,a=divmod(x+1,3**r)
        return a==0 and (2**r*t-1)%3!=0
    # Use arbitrary initial residue zero, and suppress the initial all-odd path.
    a={(0,0,0):1}
    h=w=0
    for i in range(1,N+1):
        b=defaultdict(int)
        h*=2
        w*=2
        for (s,p,x),v in a.items():
            o,e=step(p,x)
            if p==6:
                if i==10:h+=v*(1+int(s>17))
                else:
                    b[s+10,6,o]+=v
                    if s>17:b[s-17,6,e]+=v
                continue
            b[s+10,1 if s<=7 else min(4,p+1) if 1<=p<=4 else 0,o]+=v
            if s<=17:
                if i>10:w+=v
            elif p==5 or test(s-17,e) or with_mix and s-17<=caps[min(5,(s+17*(i-1))//27-1)][e]:
                if i>=10:h+=v
                else:b[s-17,6,e]+=v
            else:b[s-17,5 if p==4 else 0,e]+=v
        # A hit before depth ten is carried with state 6, requiring continued positivity.
        a=b
        if i>=10:
            u=sum(a.values())
            assert h+w+u==64*2**(i-10)
            if i in (10,12,16,64,128,192,256,384,N):yield i,h,w,u

def intervals(h,w,u):
    D=h+w+u
    scale=10**12
    return h*scale//D,-(-(h+u)*scale//D),int((1-F*(w+u)/D)*scale),-((-((1-F*w/D)*scale))//1)

