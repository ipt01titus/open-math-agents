from collections import Counter
import json
from fractions import Fraction
res=list(map(int,json.load(open('frontier.json'))['leaves'][0]['statement'].split('([')[1].split(']')[0].split(',')))
def score(x,k):
    s=0
    for _ in range(k):
        s+=10 if x%2 else -17
        if s<=0:return None
        x=(3*x+1)//2 if x%2 else x//2
    return s
c=Counter(score(x,10) for x in res)
print(c)
if None in c: del c[None]
def advance(c):
    t=Counter()
    for s,n in c.items():
        t[s+10]+=n
        if s>17:t[s-17]+=n
    return t
if __name__=='__main__':
    for i in range(10,1025):
        if i in (10,16,20,32,64,100,128,256,512,1024):
            print(i,sum(c.values()),float(Fraction(sum(c.values()),64*2**(i-10))))
        c=advance(c)
