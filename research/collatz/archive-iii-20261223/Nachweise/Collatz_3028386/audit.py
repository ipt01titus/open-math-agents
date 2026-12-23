"""Finite consistency tests only. No test of Evertse's asymptotic constant."""
from itertools import product
from fractions import Fraction
def word(w):
    b=0
    for i,e in enumerate(w):
        b=3**e*b+e*2**i
    assert 0<=b<=3**len(w)-2**len(w)
    return 3**sum(w),b,2**len(w)
def step(x):
    return (3*x+1)//2 if x%2 else x//2
def trace(x,n):
    t=[x]
    for _ in range(n):t.append(step(t[-1]))
    return t,tuple(i%2 for i in t[:-1])
def split(w,p):
    a,b,c=word(w[:p])
    h=len(w)%p
    _,b1,_=word(w[h:p]+w[:h])
    D=abs(c-a)
    sign=1 if c>a else -1
    A,B,C=word(w)
    assert D%2 and D*B==sign*(C*b1-A*b)
    assert max(b,b1,D)<=3**p
    return D,sign*b,sign*b1
def check():
    count=0
    for p in range(1,10):
        for v in product((0,1),repeat=p):
            for l in range(2*p,5*p):
                w=(v*5)[:l]
                a,b,c=word(w)
                D,U,V=split(w,p)
                # positive source with precisely this initial parity
                x=(-b*pow(a,-1,c))%c or c
                t,parity=trace(x,l)
                assert parity==w and c*t[-1]==a*x+b
                if x==t[p]:
                    assert D*x==U
                    continue
                assert abs(D*x-U)>=c and abs(D*t[-1]-V)>=a
                if U<0:assert a>2**(l-l%p)
                count+=1
    print('Nonloop periodic words checked:',count)
    cases=0
    for x in range(1,2**15+1):
        t,w=trace(x,72)
        # Disjoint test intervals and unconstrained gaps
        for p,q in [(1,1),(2,3),(3,2),(4,1)]:
            start=1
            pieces=[]
            for j in (p,q):
                while start+2*j<=72 and (w[start:start+j]!=w[start+j:start+2*j] or t[start]==t[start+j]):
                    start+=1
                if start+2*j>72:break
                end=start+2*j
                while end<72 and w[end]==w[end-j]:end+=1
                pieces.append((start,end,j))
                start=end+1
            if len(pieces)!=2:continue
            last=0
            terms=[3**sum(w)*x]
            for i,j,r in pieces:
                terms.append(2**last*word(w[last:i])[1]*3**sum(w[i:]))
                D,U,V=split(w[i:j],r)
                terms.extend([Fraction(-U*2**i*3**sum(w[i:]),D),Fraction(V*2**j*3**sum(w[j:]),D)])
                last=j
            terms.append(2**last*word(w[last:])[1])
            assert sum(terms)==2**72*t[-1]
            cases+=1
    print('Mixed decompositions checked:',cases)
if __name__=='__main__':check()
