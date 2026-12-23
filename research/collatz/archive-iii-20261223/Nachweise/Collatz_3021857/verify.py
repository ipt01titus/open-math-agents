from fractions import Fraction as F
from collections import defaultdict
C=F(5000005,1000000)
def direct():
    a={(0,F(1),C):1}
    for t in range(1,99):
        nxt=defaultdict(int)
        for (d,L,U),v in a.items():
            for e in (d,d+1):
                y=F(2**t,3**e)
                l=max(L,y)
                u=min(U,C*y)
                if l<u:nxt[e,l,u]+=v
        a=nxt
        if t>=69:
            yield sum(((8*(u-l)).__ceil__())*v for (d,l,u),v in a.items())
def halves(sign):
    a={0:1}
    yield 1
    for t in range(1,1027):
        nxt=defaultdict(int)
        for d,v in a.items():
            for e in (d,d+1):
                r=F(3**e,2**t)**sign
                if 1<r<C:nxt[e]+=v
        a=nxt
        yield sum(a.values())
def logs(u):
    v=sum(F(2,(2*j+1)*u**(2*j+1)) for j in range(400))
    return v,v+F(3,u**801)
a,b=logs(3)
c,d=logs(5)
lo=a/(b+d)
hi=b/(a+c)
left=list(halves(1))
right=list(halves(-1))
small=list(direct())
assert len(small)==30
rows=[list(map(int,l.split())) for l in open('proof.txt')]
assert len(rows)==953
for i,(m,k,N,p,q,r,s) in enumerate(rows):
    assert i+71==m
    if m<=100:
        assert k==m-2
        V=small[i]
    else:
        assert k==m+3
        V=sum(left[j]*right[k-j] for j in range(k+1))
    assert k+V==N and 64*N**2<49*2**m
    assert N**25<64**25*2**(11*m)
    assert min(q,s)>0 and q+s>N and q*r-p*s==1
    assert F(p,q)<lo-F(1,3*2**m) and F(r,s)>hi
    assert F(k,3*2**m)<F(1,1000001)
print("All 953 integer intervals verified.")
