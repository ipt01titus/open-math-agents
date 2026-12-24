"""Bounds for unrestricted pure and one-even matches plus two-even words at E>=4."""
from ekcount import intervals
from functools import lru_cache
from collections import defaultdict
from sieve import paths

def tables(K,alltwo=True):
    P=3**(K+1)
    rows=[[0]*P for _ in range(K+1)]
    for k,d,b,v in paths(end=K+2):
        if not (v.endswith("1") and 0<=k-d<=2 and d<=K):continue
        if not alltwo and k-d==2 and d>5:continue
        for y in range(b*pow(2**k,-1,3**d)%3**d,P,3**d):
            if (2**k*y-b)%3**(d+1):
                for D in range(d,K+1):rows[D][y]=max(rows[D][y],27*d-17*k)
    return rows

def long_two(K):
    P=3**(K+1)
    # last K+1 odd inputs, two internal zeros
    return {((3**(b+j)+2**(b+1)*3**j)*pow(2,-j-b-2,P)-1)%P
            for j in range(1,K+1) for b in range(K+1-j)}

def dp(K,N,mode):
    assert mode in ('lower','union','upper')
    upper=mode!='lower'
    long=long_two(K)
    base=tables(K,False)
    P=3**(K+1)
    inv=(P+1)//2
    caps=tables(K)
    odd=[(3*x+1)*inv%P for x in range(P)]
    even=[x*inv%P for x in range(P)]
    high={P-1}|{(3**j*pow(2,-j-1,P)-1)%P for j in range(1,K+1)}
    long |= high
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
            if p==5 or s-17<=(caps if i-c>=4 else base)[min(K,c-1)][y] or (
                mode=='upper' and i-c>=4 and c>=K+4 and s-17>10*K-34 and y in long) or (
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
    import sys
    for i,h,w,u in dp(7,192,sys.argv[1]):
        print(i,sys.argv[1],*intervals(h,w,u),h,w,u,flush=True)
