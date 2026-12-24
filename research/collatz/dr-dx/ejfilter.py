"""Weighted count of EF plus EJ.one on H, with moving pairs through 12/16."""
from ejcount import *
def initial(n):
    x=n
    s=p=0
    for i in range(12):
        if x%2:
            p=1 if s<=7 else min(4,p+1) if 1<=p<=4 else 0
            s+=10
            x=(3*x+1)//2
        else:
            if p==5:return 'hit'
            p=5 if p==4 else 0
            s-=17
            x//=2
            if s<=0:return 'win'
        if s<=9 and x%9 in (2,8):return 'hit'
    return s,p,x%9
def extended(weights,K):
    a=Counter()
    for n,w in weights.items():a[initial(n)]+=w
    hit=a.pop('hit',0)
    win=a.pop('win',0)
    for i in range(12,K):
        b=Counter()
        hit*=2
        win*=2
        for (s,p,x),w in a.items():
            b[s+10,1 if s<=7 else min(4,p+1) if 1<=p<=4 else 0,(15*x+5)%9]+=w
            y=5*x%9
            if p==5:hit+=w
            elif s<=17:win+=w
            elif s<=26 and y in (2,8):hit+=w
            else:b[s-17,5 if p==4 else 0,y]+=w
        a=b
        if i+1 in (16,64,128,256,K):
            z=sum(a.values())
            assert hit+win+z==sum(weights.values())*2**(i+1-12)
            yield i+1,hit,win,z

def report(K=384):
    r=roots()
    s=[n for n in r if initial(n)=='hit']
    print('initial hits, new',len(s),sum(state(n)!='hit' for n in s))
    assert all(rel(classes(n))==1 for n in s if state(n)!='hit')
    assert set(s)=={n for n in r if state(n)=='hit' or rel(classes(n))==1}
    for l,h,w,v in extended(dict.fromkeys(r,1),K):
        den=256*2**(l-12)
        # Uniform residual across non-hit 12-bit cylinders, checked in ejcount.run.
        D=13508517176729920890
        F=12161083653068372106-174692961301050252
        print(l,'binary',h*10**12//den,-(-(h+v)*10**12//den),'all',
              (D*den-F*(w+v))*10**12//(D*den),-(-(D*den-F*w)*10**12//(D*den)),flush=True)
if __name__=='__main__':report()
