from math import gcd
def logarithm(v,P):
    # floor each positive series term at scale 2^P
    scale=2**(P+1)
    t=v
    s=0
    j=1
    while t<scale:
        s+=scale//(t*j)
        t*=v*v
        j+=2
    return s,s+j+2
P=75000
A,B=logarithm(5,P)
D,E=logarithm(7,P)
a,b=A+D,B+E
c,d=2*A+D,2*B+E
low=71
for line in open("periods.txt"):
    m,M,p,q=[int(t,0) for t in line.split()]
    assert low==m and M>=m and gcd(p,q)==1 and q>0
    low=M+1
    assert a*q>p*d and (b*q-p*c)*q<c
    U=(M+4)*2**(12+(3493*M)//50000)
    assert U<q and U*q<3*2**m
assert low==524288
print('All period certificates verified')
