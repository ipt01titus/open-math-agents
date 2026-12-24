from itertools import product
A=[i for i in range(27) if i%9 in (1,5,7) or i==4]
def paths(l=0,c=0,b=0,w="",end=14):
    if l:yield (l,c,b,w)
    if l==end:return
    yield from paths(l+1,c+1,3*b+2**l,w+"1",end)
    if 27*c>17*(l+1):yield from paths(l+1,c,b,w+"0",end)
def sieve(end):
    covered=set()
    rules=[]
    for l,c,b,w in sorted(paths(end=end)):
        M=3**c
        if M<=2**l:continue
        r=b*pow(2**l,-1,M)%M
        rs=[]
        for t in range(3):
            n=r+t*M
            if (n%27 not in A and c>=2) or ((2**l*n-b)//M)%3==0:continue
            if c<=2:continue
            if any((n%3**j,j) in covered for j in range(3,c+2)):continue
            covered.add((n,c+1))
            rs.append(n)
        if rs:rules.append((l,c,b,w,r,rs))
    return covered,rules
if __name__=='__main__':
    for t in [6,7,9,10,11,12,14,16,18]:
        u,r=sieve(t)
        print(t,len(r),len(u),sum(27/3**j for n,j in u)/10)
        if t==11:
            for a in r:print(a)
