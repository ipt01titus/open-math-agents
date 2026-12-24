"""One even partner input, strict credit, positive trailing odd run. Check via inverse chains."""
from ekaudit import word

def runs(x):
    while x%3==2:
        x=(2*x-1)//3
        yield x

def compare(n,x,s):
    raw=set()
    for b,y in enumerate(runs(x),1):
        for a,m in enumerate(runs(2*y),1):
            if a>=2 and 10*(a+b)-17>s and m<n and m%3:
                raw.add(b)
    predicted=set()
    t=x+1
    b=0
    while t%3==0:
        t//=3
        b+=1
        z=2**(b+1)*t-1
        a=max(2,(s+27)//10-b)
        u,r=divmod(z,3**a)
        if not r and (2**a*u-1)%3:
            assert 0<2**a*u-1<n
            predicted.add(b)
    assert raw==predicted
    return bool(raw)

if __name__=='__main__':
    starts=prefixes=hits=0
    for n in range(1000,200001):
        if not (n%9 in [1,5,7] or n%27==4) or not word(n):continue
        x=n
        s=0
        starts+=1
        for j in range(1,1025):
            s+=10 if x%2 else -17
            if s<=0:break
            x=(3*x+1)//2 if x%2 else x//2
            prefixes+=1
            hits+=compare(n,x,s)
        else: raise AssertionError
    print('one even: starts, live positive times, hits',starts,prefixes,hits)
