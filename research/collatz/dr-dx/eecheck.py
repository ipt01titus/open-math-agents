"""Independent forward test on all smaller partners, tracking minima separately."""
def T(v):
    return (3*v+1)//2 if v%2 else v//2
def val(n,p):
    assert n>0
    i=0
    while n%p==0:
        n//=p;i+=1
    return i
def verify(limit=65535,depth=80):
    seen={}
    checked=matches=0
    best={}
    for n in range(1,limit+1):
        if n>1:
            h=val(n-1,3)
            z=n
            for j in range(val(n+1,2)+1):
                checked+=1
                if z in seen:
                    matches+=1
                    k,c,u=seen[z]
                    assert k>j+h and c>j+h
                    if h:
                        assert k>=j+h+2 and u>=2*j+2*h+3
                        if h>=2:assert k>=j+h+3 and u>=2*j+2*h+4
                    old=best.get(h,(10**9,)*3)
                    best[h]=tuple(min(a,b) for a,b in zip(old,(k-j,c-j,u-2*j)))
                z=T(z)
        v=n;c=0
        for k in range(depth+1):
            t=seen.get(v)
            if t is None:seen[v]=(k,c,k+c)
            else:seen[v]=(min(t[0],k),min(t[1],c),min(t[2],k+c))
            c+=v%2
            v=T(v)
    print(limit,depth,checked,matches,sorted(best.items()))
if __name__=='__main__':
    verify()
    for r,h in [(10,10),(20,20),(40,40),(100,100)]:
        n=1+3**h*((-2*pow(3**h,-1,2**r))%2**r)
        assert n>1 and (n+1)%2**r==0 and (n-1)%3**h==0 and n<2**r*3**h
        print(r,h,n,val(n+1,2),val(n-1,3))
