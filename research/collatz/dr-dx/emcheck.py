"""Recompute the image sets by forward paths, propagate x+1 and enumerate ten-bit initial words."""
from ekaudit import word
from ekcount import intervals
from emcount import tables,long_two
from collections import Counter
import re

def images(K,alltwo):
    P=3**(K+1)
    tab=[[0]*P for _ in range(K+1)]
    for m in range(1,3*2**(K+2),2):
        if m%3==0:continue
        x=m
        c=0
        for k in range(1,K+3):
            o=x%2
            c+=o
            s=27*c-17*k
            if s<=0 or c>K or k-c>2:break
            x=(3*x+1)//2 if o else x//2
            if o and (alltwo or k-c<2 or c<=5):
                tab[c][(x+1)%3**(c+1)]=max(tab[c][(x+1)%3**(c+1)],s)
    for c in range(1,K+1):
        for y in range(P):
            tab[c][y]=max(tab[c-1][y],tab[c][y%3**(c+1)])
    high=set()
    for m in range(2**(K+2+int(alltwo))):
        x=m
        c=0
        for k in range(1,K+3+int(alltwo)):
            o=x%2
            c+=o
            x=(3*x+1)//2 if o else x//2
            if c==K+1:
                high.add((x+1)%P)
                break
    if not alltwo:assert len(high)==K+1
    old=tables(K,alltwo)
    assert all(tab[c][1:]+tab[c][:1]==old[c] for c in range(K+1))
    return tab,high

def audit(K,N,mode):
    up=mode!='lower'
    base,high=images(K,False)
    cap,long=images(K,True)
    assert long==high|{(x+1)%3**(K+1) for x in long_two(K)}
    P=3**(K+1)
    inv=(P+1)//2
    def accept(y,s,c):
        many=10*c-s>=68
        return s<=(cap if many else base)[min(K,c-1)][y] or (mode=='upper' and many and c>=K+4 and s>10*K-34 and y in long) or up and c>=K+2 and s>10*K-17 and y in high
    states=Counter()
    hits=0
    for n in range(1024):
        w=word(n)
        if not w:continue
        y=n+1
        s=0
        for i,o in enumerate(w):
            if o=='1':y=3*y*inv%P;s+=10
            else:y=(y+1)*inv%P;s-=17
            if (o=='0' and accept(y,s,w[:i+1].count('1'))) or any(27*w[:v].count('1')-17*v<=7 and re.fullmatch('1{4,}00',w[v:i+1]) for v in range(i+1)):
                hits+=1
                break
        else:
            z=int(w.endswith('0'))
            r=len(w)-z-len(w[:10-z].rstrip('1'))
            active=r if s+17*z-10*r<=7 else 0
            p=(-1 if active>=4 else 0) if z else min(4,active)
            states[s,p,y]+=1
    odd=[3*y*inv%P for y in range(P)]
    even=[(y+1)*inv%P for y in range(P)]
    for i in range(11,N+1):
        b=Counter()
        hits*=2
        for (s,p,y),a in states.items():
            b[s+10,min(p+1,4) if p>0 else int(s<=7),odd[y]]+=a
            t=even[y]
            if p==-1:hits+=a
            elif s>17:
                if accept(t,s-17,(s-17+17*i)//27):hits+=a
                else:b[s-17,-1 if p==4 else 0,t]+=a
        states=b
        if i in (12,16,64,128,192,256,N):
            rest=sum(states.values())
            yield i,hits,2**(i-4)-hits-rest,rest

if __name__=='__main__':
    import sys
    for i,h,w,u in audit(7,192,sys.argv[1]):
        print(i,sys.argv[1],*intervals(h,w,u),h,w,u,flush=True)
