from refine import *
from math import gcd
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
def build(M=1023):
    K=M//2+100
    a,b=logbounds(2,K)
    c,d=logbounds(3,K)
    unit=2**(M+20)
    low=F(int(a/d*unit),unit)
    up=F(int(b/c*unit)+1,unit)
    V=counts(F(5),M+3)
    small=dict(refined(F(5),100))
    for m in range(71,M+1):
        N,k=small.get(m,(V[m+3]+m+3,m+3))
        l=low-F(1,3*2**m)
        P,Q,R,S=bracket(up,N)
        if not (P*S+1==Q*R and P<l*Q and R>up*S and Q+S>N):
            raise ArithmeticError(m)
        yield m,k,N,P,Q,R,S
if __name__=="__main__":
    with open('proof.txt','w') as f:
        for r in build(): print(*r,file=f)
