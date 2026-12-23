from math import gcd
from fractions import Fraction as F
import gapcalc as g
def log(v):
    x=sum(F(2,i*v**i) for i in range(1,100,2))
    return x,x+F(3,v**101)
a,b=log(5)
c,d=log(7)
l2,h2=a+c,b+d
l3,h3=2*a+c,2*b+d
A,Q=g.A,g.Q
assert gcd(A,Q)==1
assert A<Q and A*(Q*h2-A*l3)<l2
assert 0<Q*l2-A*h3 and Q*h2-A*l3<l3/(2*Q)
assert 1000*h2 <631*l3
assert (F(387200065,3*2**71)+F(A,3*2**100))*A<l2
assert 2**23*2*Q <3*2**71
assert F(2,1)**(15*25)<2**512 and 514**15<2*513**15
assert (2**16*513)>6050001+513
assert 2*2**23 < 2**25
def formula(U,r=6050000,d=2460):
    R=r+1
    B=(R+d-1)//d
    return sum((min(d,R-i*d)+1)*((631*(U+min(R,(i+1)*d))+999)//1000)+1 for i in range(B))
R=6050001
d=2460
assert (R+d-1)//d==d
assert formula(1000)==11561308530187
assert formula(1000)==g.grouped(R,1000,d)
assert formula(1000)*2000<=631*(2*(R+d)*1000+R*(R+d)+d*d*(d+1))+2000*(R+2*d)<2000*A
assert (6050000+2)*(16*47+20+6050001)+1<2**46
print("Independent interval and grouped arithmetic passed")
for u in [72,128,256,512,1000,1024,4096]:
    print(u,formula(u))
