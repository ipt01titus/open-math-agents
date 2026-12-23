"""Small exhaustive controls. Not used in proof."""
from fractions import Fraction as F
from collections import defaultdict
from itertools import product
from math import floor
def validate(k):
    m0=F(1000001,1000000)
    totals=defaultdict(int)
    for bits in product(range(2),repeat=k):
        d=[0]
        for b in bits:d.append(d[-1]+b)
        vals=[3**a*2**(k-j) for j,a in enumerate(d)]
        i=vals.index(min(vals))
        ratios=[F(z,vals[i]) for z in vals]
        heights=[]
        for x in ratios:
            h=0
            while x>=3:
                h+=1;x/=3
            heights.append(h)
        base=[a-h for a,h in zip(d,heights)]
        assert all(0<=b-a<=1 for a,b in zip(base,base[1:]))
        if ratios[0]<3*m0:
            jumps=sum(1 for j in range(1,k+1) if heights[j]>0 and heights[j-1]==0)
            assert all(base[j]==base[j-1] for j in range(1,k+1) if heights[j]>0 and heights[j-1]==0)
            assert heights[0]<=1 and jumps<=k+1-base[-1]+base[0]
            totals[i]+=32**(k+1-sum(h>0 for h in heights))
    for i,z in totals.items():
        assert F(z,32**(k+1))<=F(31,30)**(2+(37*k)//100)
for k in range(1,14):validate(k)
print("All short lift checks passed.")
