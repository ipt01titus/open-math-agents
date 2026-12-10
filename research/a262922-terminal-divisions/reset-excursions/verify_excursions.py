"""Check short reset excursions with exact rational arithmetic."""
from fractions import Fraction
from math import gcd,lcm
from collections import Counter


def excursion(R, a, max_adds=3):
    value, slope = 1, Fraction(0)
    edges=[]
    adds=0
    for m in range(a,a+200):
        if slope > 0 and value == m*slope:
            return dict(R=R,a=a,n=m,adds=adds,out=slope.numerator,edges=edges)
        g=gcd(value,m)
        edges.append((m,value,slope,g))
        if g == 1:
            adds+=1
            if adds > max_adds:
                return None
            value+=m+R
            slope+=1
        else:
            value//=g
            slope/=g
    raise ArithmeticError('Unresolved excursion')


def certify_lifts(result):
    T=1
    for m,b,s,g in result['edges']:
        h=s.denominator*b-s.numerator*m
        assert h != 0
        T=lcm(T,s.denominator*g*abs(h))
    T=lcm(T,result['n'])
    for k in (1,2,7,103):
        v=1
        for m,b,s,g in result['edges']:
            assert s.denominator and (T*s).denominator == 1
            assert v == b+k*T*s
            actual=gcd(v,m+k*T)
            assert actual == g
            v=v+m+k*T+result['R'] if g==1 else v//g
        n=result['n']+k*T
        d=gcd(v,n)
        assert d>1 and v//d==result['out']==1
    return T


def terminal_checks():
    count=0
    for m in range(2,161):
        for b in range(1,241):
            for L in range(1,min(11,m)):
                v=b
                for index in range(m-L,m):
                    g=gcd(v,index)
                    if g==1:
                        break
                    v//=g
                else:
                    assert L < b//gcd(b,m)
                    count+=1
    return count


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run without -O so assertions are active.')
    hits=Counter()
    examples={}
    for R in range(4,17):
        for a in range(1,5001):
            z=excursion(R,a)
            if z is None:
                continue
            assert z['adds']==3 and R in (4,6,8) and z['out']==1
            assert z['n']%7==1 and z['n']-a==R+3
            assert excursion(R,z['n']+1) is None
            ops=[g for _,_,_,g in z['edges']]
            assert ops[:5]==[1,2,1,2,1]
            assert ops[-1]==7
            hits[R]+=1
            examples.setdefault(R,z)
    z8=excursion(8,14389)
    assert z8 is not None and z8["n"]==14400 and z8["out"]==1
    examples[8]=z8
    for R,z in sorted(examples.items()):
        print('isolated affine excursion',R,z['a'],z['n'],'certified stride',certify_lifts(z))
    c=excursion(2,2,max_adds=2)
    assert c is not None and c['adds']==2 and c['out']==1
    print('positive control R=2, first add at 2, reset at',c['n'])
    print('65000 excursion tests',dict(hits))
    print('terminal division runs checked',terminal_checks())
