"""Finite consistency tests independent of Evertse-Ferretti's height theorem."""
from math import gcd,prod
from random import Random
def small():
    record=(0,0)
    for n in range(3,65536,2):
        x=n
        for i in range(1,1001):
            x=x//2 if x%2==0 else 3*x+1
            if x<n:
                record=max(record,(i,n));break
        else: raise ValueError(n)
    print('Ordinary first descent, maximum (steps, start) for 32767 starts:',record)
    assert 3**63092<2**100000
    assert (3*65536+1)**200 < 2**317*65536**200
    assert 63092-58500>4590
    assert 3**5<2**8
    assert 47*3+18*64 < 4096//3
    assert 2*3*4097<2**15
    print('Exact bounds for growth, coverage and mesh passed')
def val(x,p):
    assert x>0
    s=0
    while x%p==0:x//=p;s+=1
    return s
def variation(v):
    return sum(abs(a-b) for a,b in zip([0]+v,v))
def testmesh():
    # Test on generic signed terms in chronological order. Heights and local weights
    # are evaluated in real arithmetic only in this diagnostic.
    from math import log2,ceil
    rand=Random(3029713)
    for _ in range(5000):
        d=rand.randrange(2,30)
        a=sorted(rand.randrange(100) for _ in range(d))
        b=sorted((rand.randrange(100) for _ in range(d)),reverse=True)
        c=[rand.choice([1,-1])*rand.randrange(1,10000) for _ in a]
        t=[(2**i)*(3**j)*k for i,j,k in zip(a,b,c)]
        g=gcd(*t)
        z=[x//g for x in t]
        u,v=val(g,2),val(g,3)
        cp=[]
        for i,j,k,x in zip(a,b,c,z):
            w=2**max(i-u,0)*3**max(j-v,0)
            assert x%w==0 and k%(x//w)==0
            cp.append(x//w)
        H=max(map(abs,z)); h=log2(H)
        assert h>=log2(d) and sum(z)!=0
        U=[log2(abs(x))/h-1 for x in z]
        V=[-val(abs(x),2)/h for x in [sum(z)]+z[1:]]
        W=[-log2(3)*val(abs(x),3)/h for x in z]
        r=min(1.,4*h/sum(log2(abs(x)) for x in c))
        M=ceil(96*d/r)
        for row in (U,V,W):
            assert variation(row)<=32/r
            assert variation([ceil(x*M) for x in row])<=4096*d/r**2
    print('5000 signed mesh and gcd tests passed')
if __name__=='__main__':small();testmesh()
