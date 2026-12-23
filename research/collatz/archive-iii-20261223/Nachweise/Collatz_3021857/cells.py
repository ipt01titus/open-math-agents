from fractions import Fraction as F
def words(A,B,X,Y,k=69):
    # A and B bound initial x, X and Y confinement, B exclusive, slack X scaled down by 1 ppm
    a=[1]
    lo=hi=0
    p=1
    q=1
    for j in range(1,k+1):
        while 1000000*B*p<=999999*X*2**j:
            p*=3;lo+=1
        while A*q<Y*2**j:
            q*=3;hi+=1
        if lo>=hi:return 0
        a=[(u+v if lo<=d<hi else 0) for d,(u,v) in enumerate(zip([0]+a,a+[0]))]
    return sum(a)
def go(C,scale=32,k=69):
    # n in [j,j+1)*2^71/scale, j in [scale,2scale), larger by 2^b
    best=0
    unit=scale//2**(71-k)
    for j in range(scale,2*scale):
        X=j;Y=C*(j+1)
        total=sum(words(a,min(a+unit,Y),X,Y,k) for a in range(X,Y,unit))
        ratio=F(total*scale,2**60*j)
        if ratio>best:best=ratio;bi=(j,total)
    return float(best),bi
if __name__=="__main__":
    for c in (18,19,20):
        print(c,go(c),flush=True)
