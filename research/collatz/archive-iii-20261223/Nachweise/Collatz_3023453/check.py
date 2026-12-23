from math import gcd
from fractions import Fraction as F
def logarithm(v,P):
    # log((v+1)/(v-1)), denominator v >=5
    scale=2**(P+1)
    t=v
    s=0
    j=1
    while t<scale:
        s+=scale//(t*j)
        t*=v*v
        j+=2
    return s,s+j+2
P=38000
A,B=logarithm(5,P)
D,E=logarithm(7,P)
a,b=A+D,B+E
c,d=2*A+D,2*B+E
low=71
for line in open("strong.txt"):
    m,M,p,q=[int(t,0) for t in line.split()]
    assert low==m and M>=m and gcd(p,q)==1 and q>0
    low=M+1
    assert a*q>p*d and (b*q-p*c)*q<c
    k=M+3
    # Deliberately round down only after forming the rational upper bound
    U=2*(k+1)*2**int(F(1726*k,24727)+9)
    assert U<q and U*q<3*2**m
assert low==262144
def logbound(x):
    v=(x-1)/(x+1)
    u=2*sum(v**j/j for j in range(1,151,2))
    return u,u+4*v**151
p,q=15601,24727
assert gcd(p,q)==1
l,r=logbound(F(2))
s,t=logbound(F(3))
_,w=logbound(F(3239*1000001,3000000000))
assert q*(w/s+max(abs(q*l/t-p),abs(q*r/s-p)))<1726
# Independent rational rotation count by stepping through the inverse permutation.
hit=[0]*q
for j in range(1726):hit[j*pow(p,-1,q)%q]=1
from itertools import accumulate
z=list(accumulate([q*h-1726 for h in hit],initial=0))
assert z[-1]==0 and max(z)-min(z)==209030<9*q
print('Bridge and discrepancy checks passed')
from exact import words
from collections import defaultdict
def dynamic(m):
    k=m+3
    D=F(3239*3*2**m,1000*(3*2**m-k))
    def half(inverse):
        cur={0:1}
        yield 1
        for j in range(1,k+1):
            nxt=defaultdict(int)
            for i,v in cur.items():
                for e in (i,i+1):
                    h,jj=3**e,2**j
                    if inverse:h,jj=jj,h
                    if jj<h and h*D.denominator<jj*D.numerator:nxt[e]+=v
            cur=nxt
            yield sum(cur.values())
    return sum(u*v for u,v in zip(half(False),reversed(list(half(True)))))
rows=[list(map(int,l.split())) for l in open('small.txt')]
assert len(rows)==61
for i,(m,V,p,q,r,s) in enumerate(rows):
    assert i+10==m and dynamic(m)==V==words(m)
    assert q*r-p*s==1 and min(q,s)>0 and q+s>2*V and V>=m+3
    assert F(p,q)<F(a,d)-F(1,3*2**m) and F(r,s)>F(b,c)
for m in (71,72,100,128,256,512,1023,1024,2048):
    assert dynamic(m)==words(m)
for n in range(2,1024):
    x=n
    for _ in range(12):
        if x%2:x=3*x+1
        x//=2
        if x<n or F(x,n)>=F(3239,1000):break
    else: raise AssertionError(n)
print('Small denominators, short paths and comparison counts verified')
