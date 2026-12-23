from fractions import Fraction as F
from uniform import logfixed
from math import gcd
C=F(3239,1000)
def words(m):
    k=m+3
    D=C/(1-F(k,3*2**m))
    assert 3<D<4
    # Number of choices on each side of the minimum
    def side(reverse):
        A=[1]
        z=1
        for j in range(1,k+1):
            if reverse:
                if z*3<2**j:z*=3
                p,q=2**j,z
            else:
                if z<=2**j:z*=3
                p,q=z,2**j
            assert q<p<3*q
            A.append(A[-1]*(2 if 3*p*D.denominator<q*D.numerator else 1))
        return A
    L,R=side(True),side(False)
    return sum(L[i]*R[k-i] for i in range(k+1))
def bracket(x,N):
    a,b,c,d=0,1,1,1
    while b+d<=N:
        h=x.numerator*b-x.denominator*a
        i=x.denominator*c-x.numerator*d
        if h>=i:
            t=min(h//i,(N-b)//d)
            a+=t*c;b+=t*d
        else:
            t=min(i//h,(N-d)//b)
            c+=t*a;d+=t*b
    return a,b,c,d
def short():
    a,b=logfixed(1,3,200)
    c,d=logfixed(1,2,200)
    for m in range(10,71):
        V=words(m)
        p,q,r,s=bracket(F(b,c),2*V)
        assert q*r-p*s==1 and min(q,s)>0 and q+s>2*V
        assert F(p,q)<F(a,d)-F(1,3*2**m) and F(r,s)>F(b,c)
        assert V>=m+3
        yield m,V,p,q,r,s
def leave(n):
    x=n
    for t in range(1,13):
        x=(3*x+1)//2 if x%2 else x//2
        if x<n or 1000*x>=3239*n:return t
    raise AssertionError(n)
if __name__=="__main__":
    print('small maximum',max(leave(n) for n in range(2,1024)))
    with open('small.txt','w') as f:
        for row in short():print(*row,file=f)
    for m in (10,16,32,64,70,71,100,128,256,512,1023,1024):
        print(m,words(m),words(m)+m+3)
