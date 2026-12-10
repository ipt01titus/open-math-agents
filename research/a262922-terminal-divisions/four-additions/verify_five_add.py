"""Certify an affine five-add excursion from the constant 1 to 7."""
from fractions import Fraction
from math import gcd,lcm
from pathlib import Path
import json
from verify_witnesses import strip_supported

if __name__=='__main__':
    if not __debug__:raise SystemExit('Run without -O')
    w=Path(__file__).parent
    z=json.loads((w/'five-add-exit.json').read_text())
    assert (z['R'],z['a'],z['n'],z['adds'],z['out'])==(4,53,64,5,7)
    T=64
    for m,b,x,g in z['edges']:
        s=Fraction(x);det=s.denominator*b-s.numerator*m
        assert det!=0
        T=lcm(T,s.denominator*g*abs(det))
    for m,b,x,g in z['edges']:
        s=Fraction(x);S=T*s
        assert S.denominator==1
        S=S.numerator
        assert T%g==S%g==0
        det=abs((b//g)*(T//g)-(m//g)*(S//g))
        assert det and strip_supported(det,gcd(T//g,S//g))==1
    for h in (1,2,7,103):
        v=1
        for m,b,x,g in z['edges']:
            assert v==b+h*T*Fraction(x)
            assert gcd(v,m+h*T)==g
            v=v+m+h*T+4 if g==1 else v//g
        n=z['n']+h*T
        g=gcd(v,n)
        assert g>1 and v//g==7
    z['certified_stride']=T
    (w/'five-add-exit.json').write_text(json.dumps(z,indent=2)+'\n')
    print('Five-add exit from 1 to 7, certified stride',T,'all positive translates')
