from math import comb
from fractions import Fraction as F
def tail(k):
    # number of exceptional parity strings
    d=(1<<k).bit_length()
    while d and 4*3**(d-1)>2**k: d-=1
    r=s=comb(k,d)
    for i in range(d,k):
        r=r*(k-i)//(i+1)
        s+=r
    return s
def high(m,K):
    # inputs >=2^m; truncation after K
    # tail via weight 5/3, (4/3)^k (3/5)^((k-2)*log_3 2) <=3*2^(-k/21)
    assert 3**100 < 2**159
    assert (F(4,3)**159 * F(3,5)**100)**21 < F(1,2)**159
    assert F(31,32)**21 > F(1,2)
    assert (K+1)%21==0
    return sum((F(k+tail(k),2**(k-1)) for k in range(m+1,K+1)),F(0))+F(6*32,2**((K+1)//21))+F(2*K+4,2**K)
def words(k,n,w):
    # Reject if 3^d * (n+w+k) <= n*2^i. Initial interval [n,n+w).
    a=[1]
    z=n+w+k
    j=0
    for i in range(1,k+1):
        while z<=n*2**i: z*=3; j+=1
        a=[(v+u if d>=j else 0)
          for d,(v,u) in enumerate(zip([0]+a,a+[0]))]
    return sum(a)
def bound(n,w):
    k=(w-1).bit_length()
    assert w+k<n
    return k,words(k,n,w)
def rounds(n,r,e):
    # coefficient <= 1+e, residue exp(r/3) <= 1/(1-r/3)
    assert 0<r<3
    q=n*(e+r/3)/(1-r/3)
    return 1+int(q)
if __name__=="__main__":
    for m in [71,128,256,512,1024,2048]:
        n=2**m
        r=high(m,21*((m+500)//21)-1)
        e=F(1,2**(m//20))
        print(m,'R',float(r),flush=True)
        if r<F(1,2):
            w=rounds(n,r,e); k,v=bound(n,w)
            print('W',w.bit_length(),'k',k,'count bits',v.bit_length(),'power threshold',F(v.bit_length(),m),flush=True)
    for H in (2**32,2**40,2**48,2**56,2**60,2**64,2**66,2**68):
        n=2**71
        for e in [F(1,4000), F(H,2*n)]:
            w=rounds(n,F(H,n),e)
            k,v=bound(n,w)
            print(H.bit_length()-1,e,w,k,v, n//(v+1))
