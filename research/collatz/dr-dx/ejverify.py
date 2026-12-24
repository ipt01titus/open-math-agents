"""Invert T on arithmetic progressions. Compare against pairs of parity words."""
from ejcount import *
from eiverify import equal

@lru_cache(None)
def inverse(n,i,K):
    x=n
    score=0
    step=1
    for _ in range(i):
        if x%2:
            x=(3*x+1)//2
            score+=10
            step*=3
        else:
            x//=2
            score-=17
        if score<=0:return set()
    S=set()
    def back(x,D,r,p,j,k,need):
        # x+D*t and n'=r+2^i 3^j t. Need before the suffix, excluding this input.
        if k and need<=0 and (D<2**i*p or D==2**i*p and x<r):
            J=max(3,j+(D%3!=0))
            for a in range(3**(J-j)):
                if (x+D*a)%3==0:continue
                v=(r+2**i*p*a)%3**J
                if v%27 in A:S.add((v,J))
        if k==K or max(1,need)>10*(K-k):return
        need=max(1,need)
        back(2*x,2*D,r,p,j,k+1,need+17)
        if D%3:
            a=next(a for a in range(3) if (x+D*a)%3==2)
            back((2*(x+D*a)-1)//3,2*D,r+2**i*p*a,3*p,j+1,k+1,need-10)
        elif x%3==2:
            back((2*x-1)//3,2*D//3,r,p,j,k+1,need-10)
    back(x,step,n,1,0,0,score)
    return canon(S)

def test(K=16):
    R=roots()
    for n in R:
        U=set()
        for i in range(1,13):
            U.update(inverse(n%2**i,i,K))
            assert equal(canon(U),classes(n,K,i)),(n,i)
    print('reverse check',len(R)*12,'paired prefix sets',flush=True)
    # Exhaustive finite input check, without any eventual-slope simplification.
    seen={}
    def track(n,K):
        x=n
        s=0
        for i in range(1,K+1):
            s+=10 if x%2 else -17
            if s<=0:return
            x=(3*x+1)//2 if x%2 else x//2
            yield x,s
    yes=miss=extra=0
    cache={n:classes(n,K) for n in R}
    for n in range(1,200001):
        if n%3==0:continue
        if n>=1000 and n%4096 in cache and n%27 in A:
            actual=any(seen.get(x,-1)>=s for x,s in track(n,12))
            pred=any(n%3**j==v for v,j in cache[n%4096])
            yes+=actual
            miss+=actual and not pred
            extra+=pred and not actual
            if n==1135:assert not actual and not pred
        for x,s in track(n,K):seen[x]=max(s,seen.get(x,0))
    print('through 200000',yes,'actual hits',miss,'additional finite hits',extra,'unrealized predictions')
if __name__=='__main__':test()
