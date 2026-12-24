"""Two independent descriptions of transfer cylinders; exact relative densities."""
from fractions import Fraction as Q
import csv
from density import res
from sieve import A,sieve
def even4(n):
    r=0
    while n%2:n=(3*n+1)//2;r+=1
    return n%4==0,r
def step(n):
    return (3*n+1)//2 if n%2 else n//2
def brute(D):
    out=set()
    for l in range(1,D+1):
        for m in range(1,2**l,2):
            c=0;x=m
            for j in range(1,l+1):
                c+=x%2
                if 27*c<=17*j:break
                x=step(x)
            else:
                M=3**c
                if not(m<x<M and 2**l<M):continue
                for k in range(3 if c>=2 else 9):
                    n=x+k*M
                    if n%27 in A and (m+2**l*k)%3!=0:
                        out.add((n,max(c+1,3)))
    return {(n,j) for n,j in out if not any((n%3**i,i) in out for i in range(3,j))}
def verify(D):
    out,words=sieve(D)
    assert out==brute(D)
    f=sum(Q(27,10*3**j) for n,j in out)
    overlap=sum(Q(27,10*3**j) for n,j in out if n%9==5)
    combined=f+(Q(3,10)-overlap)*Q(13,64)
    print(D,len(words),len(out),f,combined,float(100*combined))
    return words
if __name__=='__main__':
    assert sum(even4(x)[0] for x in res if even4(x)[1]<=8)==12
    assert [x for x in res if even4(x)[1]>=9]==[511,1023]
    for n in range(5,500000,9):
        ok,r=even4(n)
        if ok:
            m=(n-2)//3
            a,b=n,m
            for i in range(r+2):a,b=step(a),step(b)
            assert m<n and m%3 and a==b
    for D in (6,9,11,14,18):rules=verify(D)
    with open('edrules.csv','w') as f:
        w=csv.writer(f);w.writerow(['length','odds','word','base_start','base_end','modulus','residue'])
        for l,c,b,word,x,rs in rules:
            m,rem=divmod(x*2**l-b,3**c)
            assert not rem and 0<m<x<3**c and m<2**l
            for n in rs:w.writerow([l,c,word,m,x,3**(c+1),n])
