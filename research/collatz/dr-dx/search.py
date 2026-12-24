"""Complete inverse enumeration for the DX delay. No depth or size cutoff."""
def solve(B):
    assert isinstance(B,int) and B>=0
    # z, length, rises, max run, initial run, 3^(j+B+r), 4^(j+B+1)
    stack=[(1,0,0,0,0,3**B,4**(B+1))]
    found=[];visits=depth=cuts=0
    while stack:
        z,j,r,L,l,n,d=stack.pop()
        visits+=1;depth=max(depth,j)
        if j and (z+1)**2*n<=d*3**L:found.append((z,j))
        if z%3==0:continue
        a=2 if z%3==1 else 1
        while True:
            x=((z<<a)-1)//3
            k=l+1 if a==1 else 0
            R=r+(a==1);M=max(L,k)
            N=n*(9 if a==1 else 3);D=4*d
            if x>1:
                if 2*(x-1)*3*n>=D*3**L:break
                if a>=2 and 2*(x-1)*N>=D and (x+1)**2*N>D*3**M:
                    cuts+=1
                    break
                stack.append((x,j+1,R,M,k,N,D))
            a+=2
    return visits,depth,cuts,sorted(found)
if __name__=='__main__':
    import csv,delay
    with open('hits.csv') as f:
        rows=[tuple(map(int,t)) for t in list(csv.reader(f))[1:]]
    for b in range(41):
        v,h,c,s=solve(b)
        assert s==[(x,j) for x,j,d in rows if d<=b]
    for b in [10,20,30,40,50,60]:
        v,h,c,s=solve(b)
        print(b,v,h,c,len(s),max(s),max(j for x,j in s),flush=True)
        if b<=40:assert s==delay.solve(b)[2]
