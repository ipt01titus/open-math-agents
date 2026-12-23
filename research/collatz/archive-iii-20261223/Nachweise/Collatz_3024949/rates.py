from fractions import Fraction as F
from math import gcd
from itertools import accumulate
q,p=24727,15601
R=F(3493,50000)
def ln(x):
    v=(x-1)/(x+1)
    assert 0<=v<=F(1,2)
    u=2*sum(v**j/j for j in range(1,121,2))
    return u,u+4*v**121
l,r=ln(F(2))
s,t=ln(F(3))
err=max(abs(q*l/t-p),abs(q*r/s-p))
assert gcd(p,q)==1 and l/t>F(63,100)
assert max(abs(1054*l/t-665),abs(1054*r/s-665))< F(4,100000)
assert gcd(1054,665)==1
rows=[(3000,1,5,100),(3050,373,9,190),(3100,739,9,270),(3150,1099,10,460),(3200,1454,11,1200),(3220,1594,12,2700),(3230,1664,14,6100),(3235,1698,15,14000),(3239,1726,19,400000)]
for C,h,b,P in rows:
    a=ln(F(C*1000001,3000000000))[1]
    assert q*(a/s+err)<h
    S=list(accumulate((q*(p*i%q<h)-h for i in range(q)),initial=0))
    D=max(S)-min(S)
    assert S[-1]==0 and D+h<9*q
    if C==3000:
        assert D<q
        u=ln(F(31,30))[1]/l
        rate=5*F(1,q)+F(37,100)*u+F(5,98)
        assert 5+2*u<9
    else:
        u=ln(1+F(2,2**b))[1]/l
        rate=F(h,q)+u+F(100*b,98*P)
        # Handle one extra index J=k+1 by using D/q instead of (D+h)/q
        assert F(D+h,q)+u<9
    assert rate<R
    print(C,h,b,P,D,float(rate))
assert 3*R<F(1,4)
assert F(2,1)**7>F(200,98)**4
assert F(74,3*2**71)<F(1,1000001)
assert F(1054,3*2**71)<F(1,1000000)
assert F(1,2)-F(1,2*1054)-F(1,20000)-F(1054,2*4915200)>F(4993,10000)
assert gcd(53,84)==1
alpha_lo,alpha_hi=l/t,r/s
for Q,P,e in [(24727,15601,F(2,100000)),(1054,665,F(5,100000)),(84,53,F(2,1000))]:
    assert max(abs(Q*alpha_lo-P),abs(Q*alpha_hi-P))+F(Q,3*2**71)<e
H=4915200
eps=(F(1,24727)+F(2,100000)+F(24727,H)*(F(1,1054)+F(5,100000))+
     F(1054,H)*(F(1,84)+F(2,1000))+F(84,H))
print('discrepancy',float(eps))
assert eps<F(1,10000)
assert 3**5099*4**10000>7**10000
assert 2/t-F(2,10000)+F(2,100)>F(184,100)
recip=F(2,3)/s+F(2,30000)-F(1,300)+F(1,H)
assert recip<F(6036,10000)
print('reciprocal',float(recip))
