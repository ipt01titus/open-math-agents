from fractions import Fraction as F
from math import gcd
p,q=190537,301994
def logbounds(x):
    z=F(x-1,x+1)
    lo=2*sum(z**(2*i+1)/(2*i+1) for i in range(32))
    return lo,lo+2*z**65/(65*(1-z*z))
a,b=logbounds(2)
c,d=logbounds(3)
assert c>F(10986,10000) and gcd(p,q)==1
assert -F(1,10**7)<q*a/d-p<=q*b/c-p<F(1,10**7)
caps=[]
for j in range(1,5):
    u=q*((F(1,4000)+F(632*j,3000*8192))/F(10986,10000)+F(1,10**7))
    caps.append(int(u)+1)
assert caps==[76,83,90,98]
assert sum(caps)*(F(1,8192*q)+F(2,2**71))<F(1,7100000)
assert 3**631>2**1000
print(caps, sum(caps))
