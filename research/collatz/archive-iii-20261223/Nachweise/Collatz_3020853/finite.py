from fractions import Fraction as F
def sieve(limit):
    states={(0,r):1 for r in (1,2,4,5,7,8)}
    for j in range(limit+1):
        kept={}
        for (a,r),v in states.items():
            mult=4 if r==8 else 6 if r%3==2 else 8 if r==4 else 9
            if 2000*mult*3**a>=1999*9*2**j:
                kept[a,r]=v
        yield sum(kept.values())
        states={}
        for (a,r),v in kept.items():
            for node in [(a,5*r%9),(a+1,5*(3*r+1)%9)]:
                states[node]=states.get(node,0)+v
def calc(k):
    vals=list(sieve(k))
    D=F(vals[-1],9*2**k)
    E=9+sum(max(0,v-D*9*2**i) for i,v in enumerate(vals[:-1]))
    assert F(4001,4000)/(1-F(632,3000*2048))<F(2801,2800)
    assert F(1999,2000)*(F(2801,2800)+F(k,2**71))<1
    return vals[-1],D,E,1/(D/2800+E/2**71)
if __name__=="__main__":
    for k in range(50,62):
        v,D,E,u=calc(k)
        print(k,v,float(D),float(E),int(u))
