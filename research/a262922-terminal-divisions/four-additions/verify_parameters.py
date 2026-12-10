"""Independent bounded-loop reconstruction of the four-add product table."""
from itertools import product
from math import gcd
import json
from pathlib import Path

def verify():
    found=[]
    for t,v,w in product(range(6),repeat=3):
        S=t+v+w+3
        for D in range(1,S-1):
            for A in range(2**t,S+1):
                if (t==0)!=(A==1):continue
                for B in range(2**v,2*S+1):
                    if (v==0)!=(B==1):continue
                    base=1+A+A*B
                    rhs=base*(w+1)+(1+A)*(v+1)+t
                    numerator=rhs-D*base
                    denominator=D*A*B
                    if numerator<=0 or numerator%denominator:continue
                    C=numerator//denominator
                    if C<2**w or C>3*S or (w==0)!=(C==1):continue
                    U=base+A*B*C;G=A*B*C;h=gcd(U,G)
                    found.append(dict(gaps=[t,v,w],products=[A,B,C],D=D,U=U,numerator=U//h,denominator=G//h))
    expected=json.loads(Path(__file__).with_name('parameters-4.json').read_text())
    normalize=lambda rows:sorted(json.dumps(r,sort_keys=True) for r in rows)
    assert normalize(found)==normalize(expected)
    print('Independent parameter check matched all',len(found),'rows')

if __name__=='__main__':
    if not __debug__:raise SystemExit('Run without -O')
    verify()
