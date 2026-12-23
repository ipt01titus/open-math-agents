"""Exact integer checks and a separate numerical check of the logarithmic estimate."""
from math import log2 as lg, log, ceil
from fractions import Fraction as F
assert __debug__
def ln(x):
    z=(x-1)/(x+1)
    assert 0<=z<1
    lo=sum(2*z**i/i for i in range(1,51,2))
    return lo,lo+2*z**51/(51*(1-z*z))
l,h=ln(F(2));n,j=ln(F(3))
lo,hi=F('1.58496'),F('1.58497')
assert lo<n/h<j/l<hi
al,ah=ln(lo)[0],ln(hi)[1]
bl,bh=ln(2/hi)[0],ln(2/lo)[1]
assert 3*(2-hi)*(lo-1)/(hi*ah)>F('.99')
assert 10/(15*l)<F('.99')
assert 9*(lo-1)*(2-hi)/(2*bh)>F('4.6')
assert (hi-1)/(9*bl)<F('.28')
assert 2-hi-2*ln(F(16,15))[1]/l>F('.22')
assert 5**100>2**232
assert 1/l< F('1.5')
print('Rational bounds passed')
a=lg(3);d=2-a;mu=a-1;beta=2/a
ca=d/lg(a);cb=mu/lg(beta)
count=0
def check(y):
    global count
    z=y;r=run=L=m=ordinary=f=0
    p0=lg(y+1)
    pt=p0; qt=lg(y-1)
    left=(y+1)**2;right=1
    while z>1:
        assert m<10000
        x=3*z+1
        e=(x&-x).bit_length()-1
        z=x>>e
        ordinary+=e+1
        m+=1
        if e==1:
            run+=1;r+=1
            if run>L:
                L=run;pt=lg(z+1);qt=lg(z-1)
        else:run=0
        newf=r-L
        assert newf-f in (0,1)
        left*=3**(1+newf-f);right*=4;f=newf
        if z!=1:
            count+=1
            assert right*2*(z-1)<left
            assert a*f-d*m+1e-10>=1-2*p0+ca*lg((pt+2)/(p0+2))+cb*lg((qt+8)/9)
    tau=m
    assert ordinary<=3*tau+y.bit_length()-1
    while left>4*right:
        left*=3;right*=4;m+=1
        assert m<100000
    assert m==ceil((a*f+2*p0-2)/d)
    assert 3**(m+f)*(y+1)**2<=4**(m+1)
    assert 3**(m-1+f)*(y+1)**2>4**m
    return tau,ordinary,f,m
if __name__=="__main__":
    n=0
    for y in range(3,65536,2):
        t=check(y);n+=1
        if y in (3,7,27,65535):print('y, tau, ordinary, F, first integer certificate:',y,*t)
    print('Starts:',n,'prefixes before hit:',count)
