"""Strict score gain at least 1, all open target times including zero."""
from collections import Counter
from functools import lru_cache
from ekaudit import word

@lru_cache(maxsize=400000)
def best(x,e):
    if x%3==0:return -10**9
    v=0
    if e:v=max(v,best(2*x,e-1)-17)
    if x%3==2:
        v=max(v,10+best((2*x-1)//3,e))
    return v

def run(N):
    reach={}
    hist=Counter()
    first={}
    for n in range(1,N+1):
        if not n%3:continue
        if n>=1000 and (n%9 in [1,5,7] or n%27==4) and word(n):
            x=n
            s=i=0
            least=11
            while True:
                hist['times']+=1
                threshold=s+1
                direct=min((e for e,v in reach.get(x,{}).items() if v>=threshold),default=11)
                if best(x,10)<threshold:
                    quick=11
                else:
                    quick=next(e for e in range(11) if best(x,e)>=threshold)
                assert direct==quick,(n,i,x,s,direct,quick)
                if quick<least:
                    least=quick
                    witness=(n,i,x,s,best(x,quick))
                s+=10 if x%2 else -17
                if s<=0:break
                x=(3*x+1)//2 if x%2 else x//2
                i+=1
            hist[least]+=1
            if least<11:first.setdefault(least,witness)
        x=n
        s=e=0
        while e<=10:
            b=reach.setdefault(x,{})
            b[e]=max(b.get(e,-1),s)
            e+=1-x%2
            s+=10 if x%2 else -17
            if s<=0:break
            x=(3*x+1)//2 if x%2 else x//2
    print(hist)
    print(sorted(first.items()))
if __name__=='__main__':run(200000)
