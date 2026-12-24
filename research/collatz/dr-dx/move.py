from sieve import paths,A
from eicount import canon
from fractions import Fraction as Q
from functools import lru_cache

@lru_cache(None)
def options(i,c,a,K,eqonly=False):
    out=set()
    for k,d,b,w in paths(end=K):
        if 27*(d-c)<17*(k-i):continue
        L=2**k*3**c
        R=2**i*3**d
        B=2**k*a-2**i*b
        if L>R or L==R and B>=0 or eqonly and L!=R:continue
        t=min(c,d)
        if B%3**t:continue
        j=max(3,d+1-t)
        P=3**j
        if d<c:
            if B%3**(d+1):return {(x,3) for x in A}
            continue
        r= -B//3**t*pow(2**k,-1,3**(d-t))%3**(d-t)
        for x in range(r,P,3**(d-t)):
            if x%27 in A and (L*x+B)%3**(d+1):out.add((x,j))
    return canon(out)

def classes(n,K=16,I=12,eqonly=False):
    x=n
    c=a=0
    S=set()
    for i in range(1,I+1):
        if x%2:
            a=3*a+2**(i-1)
            c+=1
            x=(3*x+1)//2
        else:x//=2
        if 27*c<=17*i:break
        S.update(options(i,c,a,K,eqonly))
    return canon(S)

def live(n,I):
    s=0
    for _ in range(I):
        s+=10 if n%2 else -17
        if s<=0:return False
        n=(3*n+1)//2 if n%2 else n//2
    return True

def roots():return [n for n in range(4096) if live(n,10)]
if __name__=='__main__':
    from collections import Counter
    for eq in [True,False]:
        a=Counter()
        for n in roots():
            T=classes(n,16,12,eq)
            a[round(sum(27/3**j/10 for x,j in T),5)]+=1
        print(len(a),a.most_common(10),sum(k*v for k,v in a.items())/256)
