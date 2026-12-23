"""Finite consistency tests. Integer arithmetic unless explicitly marked."""
from itertools import product
from math import log2,log
def small():
    record=(0,0)
    for n in range(3,65536,2):
        x=n
        for t in range(1,1001):
            x=x//2 if x%2==0 else 3*x+1
            if x<n:
                record=max(record,(t,n));break
        else: raise AssertionError(n)
    assert record==(220,35655)
    print('Ordinary descent tests: 32767, maximum (time,start):',record)
def peak():
    count=0
    for y in range(3,2**17,2):
        x=y
        for j in range(20):
            if (3*x+1)%4!=2:break
            x=(3*x+1)//2
            L=j+1
            assert 2**L*(x+1)==3**L*(y+1)
            assert (y+1)%2**(L+1)==0 and x>=3**L
            count+=1
    print('Exact rise-chain identities:',count)
def gaps():
    # one unit is 1/1000; use rational proxy alpha=1.585.
    count=0
    for n in range(11):
        for v in product([1,2,3],repeat=n):
            # DP for max suffix and maximum disjoint earlier-rise/later-fall matches
            E=R=M=open_rises=0
            for x in v:
                E=max(0,E+1585-1000*x)
                if x==1:
                    R+=1
                    open_rises+=1
                elif open_rises:
                    M+=1
                    open_rises-=1
            C=min(585*v[:j].count(1)+sum(1000*a-1585 for a in v[j:] if a>=2) for j in range(n+1))
            mismatch=min(v[:j].count(1)+sum(a>=2 for a in v[j:]) for j in range(n+1))
            assert mismatch==M and 585*R-E==C and C>=415*M
            count+=1
    print('Exact weighted gap and matching tests:',count)
def traces():
    # Floating-point cross-check of the full slack decomposition, not of its limit.
    alpha=log2(3); delta=2-alpha; mu=alpha-1
    count=0
    for y in range(65537,85537,2):
        R=[0];X=[0];H=[0.];e=[0.]
        x=y; L=t=run=0
        for m in range(1,301):
            z=3*x+1
            a=(z&-z).bit_length()-1
            e.append(e[-1]+log2(1+1/(3*x)))
            x=z>>a
            if x<y:break
            R.append(R[-1]+int(a==1))
            X.append(X[-1]+max(0,a-2))
            H.append(log2(x/y))
            run=run+1 if a==1 else 0
            if run>L:L,t=run,m
            s=t-L; F=R[m]-L
            S=alpha*F-delta*m+log2(y)+2*e[m]
            required=H[m]+X[m]+delta*(s-R[s])+X[s]+mu*(R[m]-R[t])
            assert S+1e-10>=required
            assert abs(R[m]-delta*m-H[m]-X[m]+e[m])<1e-10
            count+=1
    print('Numerical prefix checks before first drop:',count)
if __name__=='__main__':
    assert 2**84<3**53 and 3**200<2**317
    assert 1000**250000 < 500**121*997**250000
    small();peak();gaps();traces()
