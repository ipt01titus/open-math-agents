"""Bounds for unrestricted pure and one-even matches plus the three EK two-even words."""
from ekcount import intervals
from functools import lru_cache
from collections import defaultdict
from sieve import paths

def tables(K):
    P=3**(K+1)
    rows=[[0]*P for _ in range(K+1)]
    for k,d,b,v in paths(end=K+2):
        if not (v.endswith("1") and 0<=k-d<=2 and d<=K):continue
        if k-d==2 and d>5:continue
        for y in range(b*pow(2**k,-1,3**d)%3**d,P,3**d):
            if (2**k*y-b)%3**(d+1):
                for D in range(d,K+1):rows[D][y]=max(rows[D][y],27*d-17*k)
    return rows

def dp(K,N,upper):
    P=3**(K+1)
    inv=(P+1)//2
    caps=tables(K)
    odd=[(3*x+1)*inv%P for x in range(P)]
    even=[x*inv%P for x in range(P)]
    high={P-1}|{(3**j*pow(2,-j-1,P)-1)%P for j in range(1,K+1)}
    states={(0,0,0):1}
    h=w=0
    for i in range(1,N+1):
        nxt=defaultdict(int)
        h*=2
        w*=2
        for (s,p,x),v in states.items():
            if p==6:
                if i==10:h+=v*(1+int(s>17))
                else:
                    nxt[s+10,6,odd[x]]+=v
                    if s>17:nxt[s-17,6,even[x]]+=v
                continue
            nxt[s+10,1 if s<=7 else min(4,p+1) if 1<=p<=4 else 0,odd[x]]+=v
            if s<=17:
                if i>10:w+=v
                continue
            y=even[x]
            c=(s+17*(i-1))//27
            if p==5 or s-17<=caps[min(K,c-1)][y] or (
                upper and c>=K+2 and s-17>10*K-17 and y in high):
                if i>=10:h+=v
                else:nxt[s-17,6,y]+=v
            else:nxt[s-17,5 if p==4 else 0,y]+=v
        states=nxt
        if i in (10,12,16,64,128,192,256,N):
            u=sum(states.values())
            assert h+w+u==2**(i-4)
            yield i,h,w,u

if __name__=='__main__':
    for up in (False,True):
        for i,h,w,u in dp(5,384,up):
            print(i,int(up),*intervals(h,w,u),h,w,u,flush=True)
