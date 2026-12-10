"""Independent all-translates checks for the two-add returns from 7."""
from fractions import Fraction
from math import gcd
from pathlib import Path
import json


def crt(r,M,s,N):
    assert gcd(M,N)==1
    return r+M*((s-r)*pow(M,-1,N)%N),M*N


def supported(n,s):
    while True:
        h=gcd(n,s)
        if h==1:return n==1
        n//=h


def verify(row):
    r,M=0,1
    for p,s,N in row['choices']:r,M=crt(r,M,s,N)
    a=r+M*(row['length']+row['denominator']+1)
    assert a%7==3
    for u,v,w,A,g in row['edges']:
        assert (v*a+w)%A==0 and (v*M)%A==0
        value=(v*a+w)//A;stride=v*M//A;index=a+u
        assert gcd(value,index)==g and M%g==stride%g==0
        delta=abs((value//g)*(M//g)-(index//g)*(stride//g))
        assert delta>0 and supported(delta,gcd(M//g,stride//g))
    for h in (0,1,7,103):
        value=row['C']
        for u,v,w,A,g in row['edges']:
            index=a+h*M+u
            assert value==(v*(a+h*M)+w)//A
            assert gcd(value,index)==g
            value=value+index+row['R'] if g==1 else value//g
        n=a+h*M+row['length']-1
        d=gcd(value,n)
        assert d>1 and value//d==row['next']
    return dict(next=row['next'],first_update=a,reset=a+row['length']-1,stride=M,gcd_word=[e[-1] for e in row['edges']])

if __name__=='__main__':
    if not __debug__:raise SystemExit('Run without -O')
    w=Path(__file__).parent
    data=json.loads((w/'returns-R4-C7-K2.json').read_text())
    assert len(data['rows'])==28
    rows=[verify(row) for row in data['rows']]
    result=dict(count=len(rows),next_constants=sorted(set(x['next'] for x in rows)),rows=rows)
    (w/'verified-families.json').write_text(json.dumps(result,indent=2)+'\n')
    print('Verified',len(rows),'affine families on all translates. Next constants',result['next_constants'])
    print('Every family starts at modulus 3 modulo 7.')
