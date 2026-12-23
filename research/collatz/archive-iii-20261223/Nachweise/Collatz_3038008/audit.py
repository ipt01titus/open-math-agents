"""Standard library checks for DW. Run with assertions enabled."""
from itertools import product
from math import gcd, log2, comb, log
from fractions import Fraction

assert __debug__
assert 12**24 < 2**10*11**22
assert 2**15849 < 3**10000 < 2**15850
assert Fraction(414,2171) > Fraction(19,100)
assert Fraction(1168,2417) > Fraction(19,100)
assert Fraction(19,100)-Fraction(2,11)-Fraction(1,1000) > Fraction(1,200)
assert 4*10**10 * 1200 < 2**46
def E(k):return (1<<(12*k+62))*k**15
def ceildiv(a,b):return (a+b-1)//b
def cl(a):return (a-1).bit_length()
def onset(y):
    """Compute J, not 2**J, breaking early by monotonicity of E."""
    b=y.bit_length()+1
    best=None
    for k in range(1,b+1):
        if best and E(k)>=best[0]:break
        j=22+2*cl(k)+cl(b)+E(k)+ceildiv((y+16)*b,y*k)
        best=min(best or (j,k),(j,k))
    return best
def demo(b):
    # For b >= 2^32, y >= 2^(b-2). Then 0<16*b/(y*k)<1/k.
    # This fixes the ceiling without storing y.
    assert b>=2**32
    best=None
    for k in range(1,b+1):
        if best and E(k)>=best[0]:break
        j=22+2*cl(k)+cl(b)+E(k)+b//k+1
        best=min(best or (j,k),(j,k))
    return best
def checkword(w):
    # Choose odd initial residue modulo 2^(1+sum(w)).
    M=2**(1+sum(w))
    y=1
    for a in reversed(w):y=(((1<<a)*y-1)*pow(3,-1,M))%M
    y+=M*65536
    z=[y]
    for a in w:
        x,r=divmod(3*z[-1]+1,1<<a)
        assert not r and x%2 and x>=65536
        z.append(x)
    for rev in (False,True):
        q,p=(3,2) if rev else (2,3)
        v=z[-1]-1 if rev else z[0]+1
        end=z[0]-1 if rev else z[-1]+1
        params=[(1,a,2**a-4) for a in reversed(w)] if rev else [(a,1,2**a-2) for a in w]
        A=0;B=sum(b for _,b,_ in params)
        row=[(v,0,B)]
        for a,b,c in params:
            B-=b
            if c:row.append((c,A,B))
            A+=a
        t=[c*q**a*p**b for c,a,b in row]
        assert sum(t)==q**A*end and t[0]>sum(map(abs,t[1:]))
        g=gcd(*t);xs=[x//g for x in t]
        u,vp=val(g,q),val(g,p)
        assert sum(xs)%q**(A-u)==0
        lastU,lastV=0,10**9
        for (c,a,b),x in zip(row,xs):
            U,V=max(a-u,0),max(b-vp,0)
            assert U>=lastU and V<=lastV
            lastU,lastV=U,V
            cc,r=divmod(abs(x),q**U*p**V)
            assert not r and 1<=cc<=abs(c)
def val(x,p):
    k=0
    while x%p==0:k+=1;x//=p
    return k
def small(y):
    x=y
    for j in range(1,221):
        x=3*x+1 if x%2 else x//2
        if x<y:return j,y
    raise AssertionError(y)
if __name__=='__main__':
    print("Maximum first drop time and start:",max(small(y) for y in range(3,65536,2)))
    n=0
    for length in range(9):
        for w in product((1,2,3,4),repeat=length):
            checkword(w);n+=1
    print("Words, orientations:",n,2*n)
    for d in range(2,501):
        assert comb(12*d,d)**2<=2**(10*d)
        assert 2500*d*log(6*d)<2**(2**10)*d*d
        assert (2*d-1)/(11*d)+.001<.185
    for a in (32,64,100,124,125,126,128,160,256,512,1024):
        b=1<<a;j,k=demo(b)
        print(f"b=2^{a}, k={k}, J/b={j/b:.9g}")
    print('J, k for 65537:',onset(65537))
