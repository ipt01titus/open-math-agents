"""Independent check by forward iteration of all integer starts in a finite range and an alternative DP."""
from ekcount import intervals
from collections import Counter
import re
def word(n):
    w=''
    while len(w)<10:
        w+=str(n%2)
        n=(3*n+1)//2 if n%2 else n//2
        if w.count('1')*27<=17*len(w):return ''
    return w

def brute(N=200000):
    D=Counter()
    for n in range(1000,N+1):
        if not (n%9 in [1,5,7] or n%27==4) or not word(n):continue
        D['n']+=1
        x=n
        s=0
        even=False
        hits=[]
        for i in range(1,1025):
            odd=x%2
            s+=10 if odd else -17
            if s<=0:break
            even|=not odd
            x=(3*x+1)//2 if odd else x//2
            # Explicitly reconstruct all odd predecessors.
            y=x
            feasible=[]
            for k in range(1,1025):
                if y%3!=2:break
                y=(2*y-1)//3
                if y<n and y%3 and 10*k>=s:feasible.append(k)
            else:raise AssertionError
            r=(s+9)//10
            t,a=divmod(x+1,3**r)
            test=even and a==0 and (2**r*t-1)%3!=0
            assert test==bool(feasible)
            if test:
                assert min(feasible)==r
                if not hits:assert not odd
                hits.append(r)
            # Directly invert 110 and check its cancellation at i-1.
            m,b=divmod(8*x-5,9)
            if b==0 and 0<m<n and m%3 and s<=3:
                assert not odd and hits and hits[-1]<=2 and 9*m+5==4*(2*x)
                D['110']+=1
        else:raise AssertionError
        if hits:D[min(hits)]+=1
        if n==1135:assert not hits and i==13
    print('finite',D,flush=True)

# Track y=x+1 modulo 3^(K+1). Unlike ekcount, test every step and all allowed lengths.
def mixed():
    a=[[0]*729 for _ in range(6)]
    for m in range(1,128*729,2):
        if not m%3:continue
        x=m
        c=0
        for k in range(1,8):
            o=x%2
            c+=o
            s=27*c-17*k
            if s<=0 or c>5:break
            x=(3*x+1)//2 if o else x//2
            if o and c<k:
                for d in range(c,6):
                    a[d][(x+1)%729]=max(a[d][(x+1)%729],s-1)
    return a
mix=mixed()
def cross(K,N,upper=False,with_mix=False):
    assert K==5 or not with_mix
    P=3**(K+1)
    U=abs(1-P)//2+1
    # Compute maximum credit for each admissible inverse by direct forward enumeration.
    cap=[0]*P
    for m in range(1,2**K*P,2):
        if m%3==0:continue
        x=m
        for k in range(1,K+1):
            if x%2==0:break
            x=(3*x+1)//2
            cap[(x+1)%P]=max(cap[(x+1)%P],10*k)
    oddCap=cap.copy()
    if upper:cap[0]=10*N # high-score upper proxy only at even arrivals
    states=Counter()
    hits=0
    for n in range(1024):
        w=word(n)
        if not w:continue
        y=2
        s=0
        for j,o in enumerate(w):
            if o=='1':y=3*y*U%P;s+=10
            else:y=(y+1)*U%P;s-=17
            if (with_mix and o=='0' and s<=mix[min(5,w[:j+1].count('1')-1)][y]) or ('0' in w[:j+1] and s<=(oddCap[y] if o=='1' else cap[y])) or any(27*w[:v].count('1')-17*v<=7 and re.fullmatch('1{4,}00',w[v:j+1]) for v in range(j+1)):
                hits+=1
                break
        else:
            z=int(w.endswith('0'))
            r=len(w)-z-len(w[:10-z].rstrip('1'))
            active=r if s+17*z-10*r<=7 else 0
            p=(-1 if active>=4 else 0) if z else min(4,active)
            states[s,p,y]+=1
    for i in range(11,N+1):
        b=Counter()
        hits*=2
        for (s,p,y),a in states.items():
            t=3*y*U%P
            if s+10<10*i and s+10<=oddCap[t]:hits+=a
            else:b[s+10,min(p+1,4) if p>0 else int(s<=7),t]+=a
            t=(y+1)*U%P
            if p==-1:hits+=a
            elif s>17:
                if s<=17+max(cap[t],mix[5][t] if with_mix else 0):hits+=a
                else:b[s-17,-1 if p==4 else 0,t]+=a
        states=b
        if i in (12,16,64,128,192,256,384,N):
            rest=sum(states.values())
            yield i,hits,2**(i-4)-hits-rest,rest


