"""Finite audit of all words 1^a 0 1^j, independently for strict and non-strict credits."""
from ekone import runs,word
from collections import Counter
def verify(n,x,s,c,E):
    answers=[set(),set()]
    pure=False
    for j,y in enumerate(runs(x),1):
        if 10*j>=s and y<n and y%3:pure=True
        for a,m in enumerate(runs(2*y),1):
            if a<2 or m>=n or not m%3:continue
            for delta in (0,1):
                if 10*(a+j)-17>=s+delta:
                    answers[delta].add((j,a))
    assert len({j for j,a in answers[0]})<=1
    t=x+1
    J=0
    while t%3==0:
        t//=3
        J+=1
    for d in (0,1):
        if d==0 and E<2:continue
        A=max(2,(s+26+d)//10-J)
        u,r=divmod(2**(J+1)*t-1,3**A)
        triggered=J>=1 and r==0 and (2**A*u-1)%3!=0
        assert triggered==bool(answers[d])
        if triggered:
            assert (J,A) in answers[d]
            if not d and not pure:assert A+J==(s+26)//10<c
    return (bool(answers[0]),bool(answers[1]),pure)
def main():
    B=Counter()
    for n in range(1000,200001):
        if not (n%9 in [1,5,7] or n%27==4) or not word(n):continue
        B['starts']+=1
        x=n
        s=c=0
        anyhit=anystrict=False
        for i in range(1,1025):
            o=x%2
            c+=o
            s+=10 if o else -17
            if s<=0:break
            x=(3*x+1)//2 if o else x//2
            B['times']+=1
            hit,strict,pure=verify(n,x,s,c,i-c)
            if hit:
                B['meet']+=1
                anyhit=True
                if not strict and not pure:
                    B['tie_only_without_pure_here']+=1
                    if B['tie_only_without_pure_here']==1:print('example',n,i,x,s)
            if strict:
                B['strict']+=1
                anystrict=True
        else:raise AssertionError
        B['hit_starts']+=anyhit
        B['strict_starts']+=anystrict
    print(B)
if __name__=='__main__':main()
