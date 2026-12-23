"""Finite tests. No use of empirical convergence as an induction hypothesis."""
from fractions import Fraction as F
from itertools import product,combinations
def check_gaps():
    # tuple is (exponent,selected); for exponents >2 select the surplus only
    opts=[(1,0),(1,1),(2,0),(3,0),(3,1),(4,0),(4,1)]
    count=0
    for n in range(1,8):
        for v in product(opts,repeat=n):
            bits=''.join((('X' if sel else '1') if a==1 else
                         '10'+('X' if sel else '0')*(a-2)) for a,sel in v)
            bound=585*sum(a==1 and not sel for a,sel in v)
            total=0
            for gap in bits.split('X'):
                score=0
                for bit in gap: score=max(0,score+(585 if bit=='1' else -1000))
                total+=score
            assert total<=bound
            count+=1
    print('Marked words',count)
def check_charges():
    count=0
    for b in range(1,14):
        for K in range(1,b+1):
            for starts in combinations(range(1,b+1),K):
                for k in range(1,K+1):
                    cost=F()
                    for t in range(1,b+1):
                        z=[s for s in starts if s<=t]
                        first_kept=z[-k] if len(z)>k else 0
                        assert k*first_kept<=sum(z)
                        cost+=F(k*first_kept,t*(t+1))
                    assert cost<=K
                    count+=1
    print('Harmonic incidence tests',count)
    for i in range(1,65537):
        assert sum(t//4<i<=t for t in [1<<j for j in range(2,20)])<=2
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
    print('Ordinary first descent, maximum (time, start)',record)
    assert (3*65536+1)**200 < 2**317*65536**200
    assert F(415,1585)>F(2618,10000)
    assert F(415,1000) > F(1585,1000)*(F(257,1024)+F(1,128))+F(1,1024)
    assert 2*3*(47+6*7)==534
if __name__=='__main__':
    small();check_gaps();check_charges()
