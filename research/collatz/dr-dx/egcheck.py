from fractions import Fraction as Q
from math import gcd
from edcheck import brute
from sieve import sieve
from efcheck import count, orbit

F={136,4510}
covered,_=sieve(18)
assert covered==brute(18)
f=sum(Q(27,10*3**j) for v,j in covered)
overlap=sum(Q(27,10*3**max(8,j)) for v,j in covered for a in F if (a-v)%3**min(8,j)==0)
g=f+Q(len(F)*27,10*6561)-overlap
print('sieve old, overlap, new',f,overlap,g)
k,d=list(count(1024))[-1]
for v in (f,g):
    den=10**12
    low=v+(1-v)*Q(d['hit'],sum(d.values()))
    up=low+(1-v)*Q(d['open'],sum(d.values()))
    print('outward bounds in trillionths',int(low*den),-((-up*den)//1))
def path(n,k):
    t=0
    values=[n]
    for _ in range(k):
        if n%2:n=3*n+1;t+=10
        else:t-=17
        n//=2
        values.append(n)
        assert t>0
    return values,t
checks=0
for r in range(2,101):
    for b in (0,2):
        N=136+2187*b
        P=2**(r+2)
        n=N+6561*((2**r*pow(3,r+1,4)-1-N)*pow(6561,-1,P)%P)
        m=127+2048*((n-136)//2187)
        assert n%6561 in F and m<n and gcd(m,3)==1
        x,s=path(n,r+2)
        y,t=path(m,r+13)
        assert x[r]%12==2 and y[11]==3*n+2 and y[-3]==4*x[-1]
        assert x[-1]==y[-1] and t-s==2
        assert orbit(m,r+13)[0]=='1'*7+'0100'+'1'*r+'00'
        assert (n-1)%27==0 and (n-1)%81!=0
        if r==10:print('example',n,m,x[-1],s,t,set(x)&set(y))
        checks+=1
print('CRT checks',checks)

# Compare visits for many starts against all eligible endpoints.
from collections import defaultdict
targets=defaultdict(list)
for n in range(3,60001,4):
    z=n
    r=0
    while z%2:
        z=(3*z+1)//2
        r+=1
    if z%4==0:continue
    h=0
    while (n-1)%3**(h+1)==0:h+=1
    targets[(3*z+2)//4].append((n,r,h,z))
total=strong=alt=0
for m in range(1,60000):
    x=m
    c=0
    hist=[]
    for k in range(101):
        for n,r,h,z in targets.get(x,()):
            if m>=n:continue
            total+=1
            assert c>=h+r+2 and k>=h+r+3
            assert 3**h<=2**(k-c-1+h)
            if h>=2 and m%3:
                strong+=1
                assert k-c>=3
                if hist[-2]!=z:
                    alt+=1
                    assert k-c>=5
        hist.append(x)
        c+=x%2
        x=(3*x+1)//2 if x%2 else x//2
print('all meetings, sharp hypotheses, divergent tail',total,strong,alt)

# Uniform construction of one progression for each valuation h.
def build(h):
    x=5
    word=''
    for i in range(h+1):
        for e in range(4):
            q=2**(e+1)*x
            if q%3!=1:continue
            u=(q-1)//3
            if (i<h and u%3) or (i==h and u%3!=2):break
        else:raise AssertionError
        x=u
        word='1'+'0'*e+word
    L=2*word.count('0')+4
    t=(-(x+1)*pow(2**len(word),-1,3**(L+1)))%3**(L+1)
    assert t%3
    return 1+3**h*t,3**(h+L+1),'1'*L+word

for h in range(301):
    base,M,w=build(h)
    assert M==3**w.count('1')
    for r in (2,10,31):
        P=2**(r+2)
        n=base+M*((2**r*pow(3,r+1,4)-1-base)*pow(M,-1,P)%P+P)
        assert (n-1)%3**h==0 and (n-1)%3**(h+1)
        m=3*n+2
        for bit in reversed(w):
            if bit=='1':
                m,rem=divmod(2*m-1,3)
                assert not rem and m%2
            else:m*=2
        assert m<n and m%3==2
        assert orbit(m,len(w))==(w,3*n+2)
        v,t=path(m,len(w)+r+2)
        assert v[-1]==path(n,r+2)[0][-1] and t>=10*r-7
        assert len(w)<=10*(h+1)+4
    if h in (3,10,23,100,300):print('h, modulus exponent, prefix length, even inputs',h,w.count('1'),len(w),w.count('0'))
print('903 progression checks')
