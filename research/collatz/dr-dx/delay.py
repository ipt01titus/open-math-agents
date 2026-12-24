def solve(B):
    # state current odd node, length, rises, longest, initial run, numerator and denominator of (3/4)^length
    stack=[(1,0,0,0,0,3**B,4**B)]
    found=[];visits=depth=0
    while stack:
        z,j,r,L,l,n,d=stack.pop()
        visits+=1;depth=max(depth,j)
        if j and (z+1)**2*n*3**(r-L)<=4*d:found.append((z,j))
        if z%3==0:continue
        a=2 if z%3==1 else 1
        while True:
            x=((z<<a)-1)//3
            k=l+1 if a==1 else 0
            R=r+(a==1);M=max(L,k)
            if x>1:
                if 2*(x-1)*n*3*3**min(r-L,R-M)>=4*d*4:break
                stack.append((x,j+1,R,M,k,n*3,d*4))
            a+=2
    return visits,depth,sorted(found)
if __name__=='__main__':
    for b in [3,5,7,10,12,15,20]:
        n,d,s=solve(b)
        print(b,n,d,len(s),s[:10],flush=True)
