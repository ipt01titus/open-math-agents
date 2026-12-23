from confinement import *
def widths(c,K):
    C=c*F(1000001,10**6)
    a={(0,F(1),F(1)):1}
    for j in range(1,K+1):
        b={}
        for (d,L,U),v in a.items():
            for e in (d,d+1):
                z=F(3**e,2**j)
                l=min(z,L);u=max(z,U)
                if u<l*C:
                    key=(e,l,u)
                    b[key]=b.get(key,0)+v
        a=b
        if j>=60:
            yield j,[(C/u-1/l,v) for (d,l,u),v in a.items()]
def refined(c,K):
    W=list(widths(c,K+3))
    for m in range(71,K+1):
        yield m,min((sum(v*((w.numerator*2**(m+1)-1)//(w.denominator*2**j)+1) for w,v in L)+j,j) for j,L in W if j==m-2)
if __name__=="__main__":
 for m,v in refined(F(5),85):
    print(m,v)
