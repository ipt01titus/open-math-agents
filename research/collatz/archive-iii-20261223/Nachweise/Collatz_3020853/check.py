from finite import *
from count import words
from functools import lru_cache
def rev(k):
    @lru_cache(None)
    def visit(r,a,j):
        q={2:6,5:6,8:4,4:8}.get(r,9)
        if q*2000*3**a < 9*1999*2**j:return 0
        if j==k:return 1
        return visit(r*5%9,a,j+1)+visit((r*6+5)%9,a+1,j+1)
    return sum(visit(r,0,0) for r in range(9) if r%3)
def direct(k):
    s=0
    for x in range(1,9*2**k+1):
        if not x%3: continue
        a=1
        for j in range(k+1):
            m=4 if x%9==8 else 8 if x%9==4 else 6 if x%3==2 else 9
            if a*m*2000<1999*9*2**j:break
            if x%2:a*=3;x=(3*x+1)//2
            else:x//=2
        else:s+=1
    return s
for k,v in enumerate(sieve(56)):
    assert rev(k)==v
    if k<=15: assert direct(k)==v
v,D,E,u=calc(56)
assert u>6388000
assert 4*3**37>9*2**56 and 3**631>2**1000
print(v,D,E,u)
# Independent count via Sparre Andersen recurrence, strict barrier at 1.
from math import comb
A=[1]
B=[0]
for k in range(1,150):
    B.append(sum(comb(k,d) for d in range(k+1) if 3**d>2**k))
    r=sum(A[k-j]*B[j] for j in range(1,k+1))
    assert r%k==0
    A.append(r//k)
    assert A[-1]==words(k,2**300,1)
print("passed")
