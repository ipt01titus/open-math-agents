"""Finite mechanical alignment bounds. Python 3.10+."""
from math import isqrt
def log3over(x):
    # sufficient k with 3**k > x
    return (631*x.bit_length()+999)//1000
def bound(x,N,r,d=None,distinct=False):
    """If cost <= r (pad by empty runs), N cannot exceed this bound."""
    assert min(x,N)>0 and r>=0
    d=d or isqrt(r)+1
    assert d>=1
    K=log3over(((2*N)**15+N)<<(d+2))
    B=r
    for i in range(0,r+1,d):
        a=min(d,r+1-i)
        L=log3over((x+N)<<(i+a))
        if not distinct:L=max(L,2*K+2)
        B+=a*(L-1)+L+1
    return B
def certificate(x,N,r,d=None):
    B=bound(x,N,r,d)
    assert B<N
    return B
if __name__=='__main__':
    assert 3**631>2**1000
    assert 4**241>3**241*2**100 and 3**200<2**317
    assert 585*482<=282000
    for N in [10**6,10**8,10**10,10**12]:
        # Search, then retain explicit certificates. No monotonicity needed.
        lo,hi=0,2*isqrt(N)
        while lo+1<hi:
            r=(lo+hi)//2
            if bound(2**72,N,r)<N:lo=r
            else:hi=r
        print(N,lo+1,isqrt(lo)+1,certificate(2**72,N,lo))
