from uniform import *
def budget(m):
    k=m+3
    return (k+1) << (9+(1726*k)//24727+(0 if k+1<=524288 else (22*(k+1)+524287)//524288))
def make():
    P=40000
    a,b=logfixed(1,3,P)
    c,d=logfixed(1,2,P)
    x,y=a,d
    p,q,r,s=0,1,1,0
    for m in [71]+[2**i for i in range(7,18)]:
        M=2**m.bit_length()-1
        N=2*budget(M)
        while q<=N or p*d>=q*a:
            t,w=divmod(x,y);x,y=y,w
            p,q,r,s=r,s,p+t*r,q+t*s
        assert p*d<q*a and gcd(p,q)==1
        assert (q*b-p*c)*q<c
        assert q>N and N*q < 3*2**m
        print(m,M,N.bit_length(),q.bit_length(),flush=True)
        yield m,M,p,q
if __name__=="__main__":
    constants()
    with open('strong.txt','w') as f:
        for m,M,p,q in make():print(m,M,hex(p),hex(q),file=f)
