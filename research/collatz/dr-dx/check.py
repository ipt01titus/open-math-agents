"""Cross-check by first passage convolution and explicit modular enumeration."""
from density import *
from math import comb, log2
from decimal import Decimal, getcontext
import csv
getcontext().prec=16
assert {i for i in range(1024) if score(i,10)}==set(res)
trits=[x for x in range(27) if x%9 in (1,5,7) or x==4]
assert len(trits)==10
counts=[]
first=[0]
remaining=1
state=Counter({0:1})
for j in range(1,1025):
    q=17*j//27
    f=comb(j,q)-sum(fi*comb(j-i,q-17*i//27) for i,fi in enumerate(first) if fi)
    assert f>=0
    first.append(f)
    remaining=2*remaining-f
    state=advance(state)
    assert sum(state.values())==remaining
    if j==10:assert state==c
    if j>=10:
        counts.append([j,remaining,64*2**(j-10),Decimal(remaining)/Decimal(64*2**(j-10))])
assert all(counts[i][1] == counts[i-1][1]*2-first[i+10] for i in range(1,len(counts)))
for j in (10,16,20):
    hist=Counter()
    for r in res:
        for i in range(2**(j-10)):
            x=r+1024*i
            for b in range(27):
                y=x+b*2**j
                if y%27 in trits:
                    if y<1000:y+=27*2**j
                    if score(y,j):hist[y%27]+=1
    print(j,hist)
    assert hist==Counter({b:counts[j-10][1] for b in trits})
with open('density.csv','w') as f:
    w=csv.writer(f);w.writerow(['depth','open_per_ternary_class','initial_per_ternary_class','open_fraction']);w.writerows(counts)
print('exponent',log2((51**27+50**27)/(51**17*50**10)))
# Mean of the limiting first passage distribution, with a rigorous tail enclosure.
partial=10+sum(Fraction(r,n) for j,r,n,_ in counts[:-1])
den=64*2**(1024-10)
lo=partial+Fraction(2*sum(s*n for s,n in state.items()),7*den)
hi=lo+Fraction(32*sum(state.values()),7*den)
getcontext().prec=32
print('mean bounds',Decimal(lo.numerator)/Decimal(lo.denominator),Decimal(hi.numerator)/Decimal(hi.denominator))
assert Fraction("22.93510519969806406") < lo <= hi < Fraction("22.93510519969806409")
