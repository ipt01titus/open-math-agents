from single import walk
def check(x,m):
    v=x
    j=odd=0
    while v!=1:
        odd+=v%2
        v=(3*v+1)//2 if v%2 else v//2
        j+=1
    assert m==odd
    h=max(0,(27*m-17*j+6)//7)
    assert h==0 or 27*(m+h-1)>17*(j+2*h-2)
    for _ in range(2*h):
        odd+=v%2
        v=(3*v+1)//2 if v%2 else v//2
    assert 27*odd<=17*(j+2*h)
    return h
if __name__=='__main__':
    import json
    residues=set(map(int,json.load(open('frontier.json'))['leaves'][0]['statement'].split('([')[1].split(']')[0].split(',')))
    _,hits=walk(40)
    print([(x,j,check(x,j)) for x,j in hits if x>=1000 and x%1024 in residues and (x%9 in (1,5,7) or x%27==4)])
    print(max(check(x,j) for x,j in hits))
    for k in (16,20):
        solved=0
        for r in residues:
            for n in range(r,2**k,1024):
                v=n;odd=0
                for j in range(1,k+1):
                    odd+=v%2
                    v=(3*v+1)//2 if v%2 else v//2
                    if 27*odd<=17*j:
                        solved+=1;break
        print(k,solved,len(residues)*2**(k-10))
