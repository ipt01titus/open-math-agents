from fractions import Fraction as F
from math import gcd
A=11571718688839
Q=18340740190704
r=6050000
d=2460
def logs(x):
    z=F(x-1,x+1)
    l=2*sum(z**i/i for i in range(1,151,2))
    return l,l+4*z**151
a,b=logs(2);c,f=logs(3)
assert gcd(A,Q)==1 and 0<Q*a-A*f and 2*Q*(Q*b-A*c)<c
assert a>F(693,1000) and b/f<F(631,1000) and b/c<F(631,1000)
assert 3**64>2**100
assert F(64*r+65,3*2**71)+F(A,3*2**100)<a/A
assert F(2**23,3*2**71)<c/(2*Q)
assert 2**(25*15)<2**512
def L(t):return (631*t+999)//1000
def grouped(R,U,d):
    return sum((min(d,R-i)+1)*L(U+min(R,i+d))+1 for i in range(0,R,d))
w=grouped(r+1,1000,d)
assert w<A
assert (r+2)*(16*47+20+r+1)+1 <2**46
print('period lower',A,'piece upper',w,'gap',A-w)
print('correction',float(F(64*r+65,3*2**71)+F(A,3*2**100)),'lower',float(a/A))
