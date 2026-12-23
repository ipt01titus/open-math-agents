from fractions import Fraction as F
def halves(C,K):
 # lo <= 3^d/2^j < hi. negative prefix reversed for before minimum.
 num,den=C.numerator,C.denominator
 def one(rev):
    arr={0:1}
    yield 1
    for j in range(1,K+1):
        nxt={}
        for d,v in arr.items():
            for e in (d,d+1):
                a,b=3**e,2**j
                if rev:a,b=b,a
                if b<a and den*a<num*b:nxt[e]=nxt.get(e,0)+v
        yield sum(nxt.values())
        arr=nxt
 return list(one(True)),list(one(False))
def counts(c,K):
 x,y=halves(c*F(1000001,1000000),K)
 return [sum(x[i]*y[k-i] for i in range(k+1)) for k in range(K+1)]
def logbounds(x,K):
    z=F(x-1,x+1)
    lo=2*sum(z**(2*i+1)/(2*i+1) for i in range(K))
    return lo,lo+2*z**(2*K+1)/((2*K+1)*(1-z*z))
def rationals(K):
 a,b=logbounds(2,K)
 c,d=logbounds(3,K)
 x=a/d;y=b/c
 p,r=0,1;q,s=1,0
 while x.numerator//x.denominator==y.numerator//y.denominator:
    f=int(x)
    x,y=1/(y-f),1/(x-f)
    p,r=r,p+f*r;q,s=s,q+f*s
    if r*c>0 and r*d<s*a:
        yield r,s
def test(C,M,verbose=False):
 R=list(rationals(M//2+100))
 v=counts(C,M+4)
 fails=[];bad=0;worst=None
 for m in range(71,M+1):
    w=min((v[k]*(((C-1)*2**(m+1)-1)//2**k+1)+k,k) for k in range(m-5,m+5))
    N,k=w
    p,q=next((p,q) for p,q in R if q>N)
    ratio=F(N*q,3*2**m)
    if ratio>bad:bad=ratio;worst=m
    if ratio>=1:fails.append(m)
    if verbose:print(m,k,N,p,q,float(ratio))
 print('result',C,M,worst,float(bad),fails[:6],len(fails),flush=True)
if __name__=="__main__":
 for c in [F(4),F(17,4),F(9,2),F(19,4),F(5)]:
    test(c,512)
