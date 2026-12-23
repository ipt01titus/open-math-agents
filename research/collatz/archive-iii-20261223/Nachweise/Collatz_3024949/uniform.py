from math import gcd
from fractions import Fraction as F
def logfixed(u,v,P):
    # log((v+u)/(v-u)), 0 < 2u <= v. Scale by 2^P.
    assert 0<2*u<=v
    s=1<<P
    z=(u*s)//v
    total=0
    M=(P+1)//2
    for i in range(M):
        total+=z//(2*i+1)
        z=z*(u*u)//(v*v)
    return 2*total,2*total+6*M+2
def constants():
    a,b=logfixed(1,3,150)
    c,d=logfixed(1,2,150)
    u=3239*1000001
    v=3000*1000000
    _,z=logfixed(u-v,u+v,150)
    p,q,h=15601,24727,1726
    assert gcd(p,q)==1
    assert q*(z+max(abs(q*a-p*d),abs(q*b-p*c)))<h*c
    acc=[0]
    for i in range(q):acc.append(acc[-1]+q*(p*i%q<h)-h)
    assert acc[-1]==0 and max(acc)-min(acc)<9*q
    print('span',max(acc)-min(acc),'/',q)
