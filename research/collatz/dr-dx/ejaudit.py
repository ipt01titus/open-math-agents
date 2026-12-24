"""Cross-check the binary count by the last two odd positions and the ternary count by prefix removal."""
from ejfilter import *
def history(n):
    w=''
    s=0
    for _ in range(12):
        w+=str(n%2)
        n=(3*n+1)//2 if n%2 else n//2
        s+=10 if w[-1]=='1' else -17
        if w.endswith('00'):
            l=len(w[:-2])-len(w[:-2].rstrip('1'))
            if l>=4 and s+34-10*l<=7:return 'hit'
        if s<=0:return 'win'
        if s<=9 and n%9 in (2,8):return 'hit'
    z=len(w)-len(w.rstrip('0'))
    cut=w.rstrip('0')[:-1]
    g=len(cut)-len(cut.rstrip('0'))
    v=w.rstrip('0')
    j=len(v)-len(v.rstrip('1'))
    ok=s+17*z-10*j<=7
    p=min(4,j) if ok and z==0 else 5 if z==1 and ok and j>=4 else 0
    return s,z%6,g%2,p
def check(K=384):
    a=Counter(map(history,roots()))
    h=a.pop('hit',0)
    w=a.pop('win',0)
    expected={i:t for i,*t in extended(dict.fromkeys(roots(),1),K)}
    # Immediately after an odd input, residue mod 9 is 8 for adjacent
    # last two odd inputs (or even gap), and 2 for an odd gap.
    for i in range(13,K+1):
        h*=2
        w*=2
        b=Counter()
        for (s,z,g,p),m in a.items():
            r=(z+1)%6
            b[s+10,0,z%2,1 if s<=7 else min(4,p+1) if p in (1,2,3,4) else 0]+=m
            if p==5:h+=m
            elif s<=17:w+=m
            elif s<=26 and ((2 if g else 8)*pow(5,r,9))%9 in (2,8):h+=m
            else:b[s-17,r,g,5 if p==4 else 0]+=m
        a=b
        if i in expected:
            assert [h,w,sum(a.values())]==expected[i],(i,h,w,expected[i])
            print('history',i,'OK',flush=True)
def overlap():
    # Compare intersections with old cylinders using containment in each direction.
    r=roots()
    C=classes(r[0],I=1)
    assert all(classes(n,I=1)==C for n in r)
    Z={frozenset(classes(n)) for n in r if initial(n)!='hit'}
    new=canon(set().union(*Z))
    U=old()
    def extra(S):
        s=canon({(x,k) for x,k in S if not any((x%3**j,j) in U for j in range(3,k+1))})
        t={(x,k) for x,k in U if any((x%3**j,j) in s for j in range(3,min(k,18)))}
        return rel(s)-rel(t)
    f=extra(C)
    assert extra(new)==f==Q(174692961301050252,13508517176729920890)
    print('i=1',len(C),'classes, extra',f,'remaining',1-rel(U)-f,flush=True)
if __name__=='__main__':
    check()
    overlap()
