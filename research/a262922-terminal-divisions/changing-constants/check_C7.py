"""Independent product and residue check after the R=4 reset to 7."""
from fractions import Fraction
from math import gcd,isqrt
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"four-additions"))
import json
from check_masks import possible,STATS


def divisors(n):
    return [d for d in range(2,n+1) if n%d==0]


def finite_products():
    nonzero=[]
    # The kernel-checked general bounds give t,v<=10 and A<=40 when D!=0.
    for D in range(-7,4):
        if D==0:continue
        for t in range(11):
            for v in range(11):
                for A in range(1,41):
                    if A<2**t or (t==0)!=(A==1):continue
                    numerator=(A+1)*(v+1-D)+t-6
                    divisor=D*A
                    if numerator%divisor:continue
                    B=numerator//divisor
                    if B>=2**v and ((v==0)==(B==1)):
                        nonzero.append((D,t,v,A,B))
    assert nonzero==[]
    zero=[]
    # At D=0 the equation itself bounds A by 5.
    for t in range(11):
        for v in range(11):
            for A in range(1,6):
                if A>=2**t and ((t==0)==(A==1)) and (A+1)*(v+1)+t==6:
                    zero.append((t,v,A))
    assert zero==[(0,2,1),(1,0,4)]
    # In the second row, the first fixed gcd 4 would have to divide 10.
    assert 10%4!=0
    return zero


def candidates():
    # The remaining row has two consecutive adds, two fixed divisions, and
    # one more add. The final division run has length three.
    for g in divisors(12):
        for h in divisors(10):
            yield [1,1,g,h,1]


def model(ops):
    R,C,L=4,7,3
    distance=len(ops)+L
    v,w,A=0,C,1
    edges=[];primes=set()
    from check_masks import factors
    for i,g in enumerate(ops):
        d=distance-i
        det=w+v*d
        if det==0:return None
        primes|=factors(det)|factors(A*g)
        edges.append((d,v,w,A,g))
        if g==1:v,w=v+A,w+A*(R-d)
        else:A*=g
    slope=Fraction(v,A)
    assert w==0
    primes|=factors(slope.numerator)|factors(slope.denominator)
    for j in range(1,L+1):primes|=factors(j)
    return L,slope,edges,sorted(primes)


def two_add_rows():
    found=[]
    for D in range(-7,4):
        if D==0:continue
        for t in range(11):
            for A in range(1,30):
                if A>=2**t and ((t==0)==(A==1)) and D*(A+1)==t-6:
                    found.append((D,t,A))
    assert found==[(-3,0,1),(-1,1,4)]
    # The first row violates the terminal numerator bound, and in the second
    # row the first divisor 4 fails the fixed determinant 10.
    assert 3-(-3)>=2 and 10%4!=0
    # D=0 forces six first-gap divisions. At the fourth one the determinant
    # is 7, so the first-add modulus must be 3 modulo 7.
    assert 11-4==7 and (3+4)%7==0
    # The known five-add 1-to-7 word ends at n=1 modulo 7. Its next first-add
    # modulus is n+1=2 modulo 7, which is incompatible.
    assert (1+1)%7!=3
    return found

if __name__=='__main__':
    if not __debug__:raise SystemExit('Run without -O')
    rows=finite_products();two=two_add_rows();count=0
    for word in candidates():
        m=model(word)
        if m is None:continue
        result=possible(m)
        assert result is None or result is False
        count+=1
    assert count==15
    summary=dict(three_add_nonzero_D_rows=0,three_add_zero_D_rows=rows,two_add_nonzero_D_rows=two,internal_words_checked=count,**STATS,conclusion='No three-add excursion from 7 at R=4. Any two-add excursion must start at 3 modulo 7. The known 1-to-7 word therefore requires at least four additions before its next reset.')
    Path(__file__).with_name('C7-certificate.json').write_text(json.dumps(summary,indent=2)+'\n')
    print(summary)
