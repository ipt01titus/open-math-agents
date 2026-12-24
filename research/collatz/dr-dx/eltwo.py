"""Cross-check two even inputs at open targets with at least four even inputs."""
from ekone import runs,word
from elverify import verify
from collections import Counter
def split(v):
    assert v>0
    j=0
    while v%3==0:
        v//=3
        j+=1
    return j,v
def fast(x,s):
    J,t=split(x+1)
    if J==0:return set()
    out=set()
    z=2**(J+1)*t-1
    b,u=split(z)
    def test(j,b,v):
        a=max(2,4-b,(s+43)//10-j-b)
        q,r=divmod(v,3**a)
        if not r and (2**a*q-1)%3:out.add((j,b,a,2**a*q-1))
    if b:test(J,b,2**(b+1)*u-1)
    if J>=2:test(J-1,0,2**(J+1)*3*t-3)
    return out
def slow(n,x,s):
    out={}
    for j,y in enumerate(runs(x),1):
        for b,z in enumerate([2*y,*runs(2*y)]):
            for a,m in enumerate(runs(2*z),1):
                if a<2 or a+b<4 or m>=n or not m%3 or 10*(a+b+j)-34<s:continue
                out.setdefault((j,b),(j,b,a,m))
    return set(out.values())
if __name__=='__main__':
    C=Counter()
    for n in range(1000,200001):
        if not (n%9 in [1,5,7] or n%27==4) or not word(n):continue
        x=n
        s=e=0
        for i in range(1,1025):
            o=x%2
            e+=1-o
            s+=10 if o else -17
            if s<=0:break
            x=(3*x+1)//2 if o else x//2
            if e<4:continue
            C['times']+=1
            r=fast(x,s)
            assert r==slow(n,x,s),(n,i,x,s,r,slow(n,x,s))
            C[len(r)]+=1
            if r:
                one,_,pure=verify(n,x,s,i-e,e)
                for j,b,a,m in r:
                    C['separated' if b else 'adjacent']+=1
                    if not one and not pure:
                        assert a+b+j==(s+43)//10<i-e
                        C['residual_pairs']+=1
                        if a+b+j>5:C['long_residual_pairs']+=1
        else:raise AssertionError
    print(C)
