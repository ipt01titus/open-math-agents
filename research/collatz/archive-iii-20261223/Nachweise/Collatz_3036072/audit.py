from math import log2 as lg, log, isclose
from itertools import product,groupby
from fractions import Fraction as F

# Rational enclosures via log(x)=2 atanh((x-1)/(x+1)).
def ln(x):
    z=(x-1)/(x+1)
    assert 0<=z<1
    lo=sum(2*z**i/i for i in range(1,51,2))
    return lo,lo+2*z**51/(51*(1-z*z))
l,h=ln(F(2))
a,b=ln(F(3))
lo,hi=a/h,b/l
assert F('1.58496')<lo<hi<F('1.58497')
# Round outwards before the next series.
lo=F('1.584962500721156')
hi=F('1.584962500721157')
assert lo<a/h<b/l<hi
al,ah=ln(lo)[0],ln(hi)[1]
bl,bh=ln(2/hi)[0],ln(2/lo)[1]
cl=(2-hi)*l/ah+(lo-1)*l/bh
ch=(2-lo)*h/al+(hi-1)*h/bl
assert F('2.367922')<cl<ch<F('2.367923') and cl/hi>F('1.49399')
assert (lo-1)/(hi*ah)>F('.5') and (2-hi)/(2*bh)>F('.8')
assert (hi-1)*(3-lo)/(16*bl)<F('.23')
assert 5**18 < 2**42
print("Rational constant bounds passed")
def descent(y):
    z=y
    for j in range(1,221):
        z=3*z+1 if z%2 else z//2
        if z<y:return j,y
    raise AssertionError(y)
print('Small starts:',32767,'maximum:',max(descent(y) for y in range(3,65536,2)))
a=lg(3); u=a-1; d=2-a; b=2/a; C=d/lg(a)+u/lg(b)
def test(w):
    # Find the odd residue mod 2^(1+sum w) giving the prescribed word.
    k=sum(w); v=1
    for r in reversed(w): v=(2**r*v-1)*pow(3,-1,2**(k+1))%2**(k+1)
    y=v+2**(2*k+18)
    z=[y]; err=[0.]
    for r in w:
        x=z[-1]; q,rem=divmod(3*x+1,2**r)
        assert not rem and q%2 and q>=65536
        z.append(q);err.append(err[-1]+lg(1+1/(3*x)))
    p=[lg(x+1) for x in z]
    m=len(w);R=w.count(1); X=sum(max(r-2,0) for r in w)
    assert isclose(R,d*m+lg(z[-1]/y)+X-err[-1],abs_tol=1e-10)
    i=0; L=0; ends=[0]
    for r,g in groupby(w):
        j=i+len(list(g)); length=j-i
        if r==1:
            assert 2**length*(z[j]+1)==3**length*(z[i]+1)
            if length>L:L=length;ends=[]
            if length==L:ends.append(j)
        if r==2:
            assert 4**length*(z[j]-1)==3**length*(z[i]-1)
            assert (z[j]-1)%(2*3**length)==0
        i=j
    for t in ends:
        D=t-w[:t].count(1);Q=w[t:].count(1);Xtail=sum(max(r-2,0) for r in w[t:])
        assert d*(D+1)>=d*log(p[t]/p[0],a)+2*err[t]-1e-10
        assert u*(Q+1)+Xtail>=u*log(p[t]/p[-1],b)+2*(err[-1]-err[t])-1e-10
        if min(z)>=y:
            assert a*(R-L)-d*m+lg(y)+1>=C*lg(p[t]/p[0])-1e-10
    return int(min(z)>=y),len(ends)
total=kept=checks=0
for m in range(11):
    for w in product((1,2,3),repeat=m):
        n,j=test(w);total+=1;kept+=n;checks+=j
print('Words:',total,'no descent:',kept,'splits:',checks)
for k in range(1,257):test((1,)*k+(2,)*k+(3,4,7))
print('Additional long words:',256)
