"""Exact stride certificates for previously published A262922 reset words.

Uses Python's standard library. The all-translate test is independent of the
radical formula used to compute each proposed least stride.
"""
from fractions import Fraction
from math import gcd, lcm
from pathlib import Path
import argparse
import json


def prime_factors(n):
    n = abs(n)
    assert n > 0
    result = []
    d = 2
    while d*d <= n:
        if n % d == 0:
            result.append(d)
            while n % d == 0:
                n //= d
        d += 1
    if n > 1:
        result.append(n)
    return result


def radical(n):
    result = 1
    for p in prime_factors(n):
        result *= p
    return result


def supported(n, s):
    """Whether every prime of positive n divides s, without factorization."""
    assert n > 0
    while n > 1:
        d = gcd(n, s)
        if d == 1:
            return False
        n //= d
    return True


def constant_gcd(B, m, slope, T, g):
    """Independent primitive-pair determinant test, including integrality."""
    S = T*slope
    if S.denominator != 1 or T % g or int(S) % g:
        return False
    assert gcd(B, m) == g
    x, y, P, Q = B//g, m//g, int(S)//g, T//g
    determinant = abs(Q*x-P*y)
    assert determinant > 0
    return supported(determinant, gcd(P, Q))


def certify(R, C, a, word, output, old_stride):
    B, slope, T = C, Fraction(0), 1
    lanes = []
    for u, g in enumerate(word):
        m = a+u
        assert gcd(B, m) == g
        p, q = slope.numerator, slope.denominator
        h = q*B-p*m
        assert h != 0 and h % g == 0
        clock = q*g*radical(abs(h)//g)
        T = lcm(T, clock)
        lanes.append(dict(value=B, modulus=m, slope=str(slope), gcd=g,
                          determinant=h, clock=clock))
        if g == 1:
            B += m+R
            slope += 1
        else:
            B //= g
            slope /= g
    n = a+len(word)
    assert B == slope*n and output == slope.numerator
    assert n % slope.denominator == 0
    T = lcm(T, slope.denominator)
    assert old_stride % T == 0

    def valid_stride(t):
        return t % slope.denominator == 0 and all(
            constant_gcd(row['value'], row['modulus'], Fraction(row['slope']),
                         t, row['gcd']) for row in lanes)

    assert valid_stride(T)
    # A proper divisor of T omits at least one of these prime powers.
    rejected = []
    for p in prime_factors(T):
        assert not valid_stride(T//p)
        rejected.append(dict(prime=p, rejected_stride=T//p))
    # Direct recurrence checks at four widely separated positive translates.
    # At a formal reset of gcd one, the zero translate is not yet a reset.
    start = 0 if gcd(B, n) > 1 else 1
    for k in (start, start+1, start+7, start+103):
        x = C
        for u, row in enumerate(lanes):
            m = a+k*T+u
            assert x == row['value']+k*T*Fraction(row['slope'])
            g = gcd(x, m)
            assert g == row['gcd']
            x = x+m+R if g == 1 else x//g
        d = gcd(x, n+k*T)
        assert d > 1 and x//d == output
    return dict(R=R, C=C, first_update=a, reset=n, output=output,
                word=word, least_stride=T, previous_stride=old_stride,
                improvement_factor=old_stride//T, tail_start=start,
                lanes=lanes, minimality_checks=rejected)


def main():
    if not __debug__:
        raise SystemExit('Run without -O so assertions remain enabled.')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--previous', type=Path, default=Path(__file__).resolve().parents[1]
                        / 'changing-constants' / 'verified-families.json')
    args = parser.parse_args()
    rows = [certify(4, 1, 53, [1,2,1,8,1,2,1,3,1,2,7], 7, 52365398400)]
    assert rows[0]['least_stride'] == 83119680
    previous = json.loads(args.previous.read_text())
    assert previous['count'] == len(previous['rows']) == 28
    rows += [certify(4, 7, x['first_update'], x['gcd_word'], x['next'], x['stride'])
             for x in previous['rows']]
    result = dict(count=len(rows), scope='Local reset words only, no closed cycle', rows=rows)
    Path(__file__).with_name('clock-certificates.json').write_text(
        json.dumps(result, indent=2)+'\n')
    print('Certified least strides for', len(rows), 'local affine words.')
    print('1-to-7 word least stride', rows[0]['least_stride'],
          'improvement factor', rows[0]['improvement_factor'])
    print('All', sum(len(x['minimality_checks']) for x in rows),
          'prime-removal minimality checks passed.')


if __name__ == '__main__':
    main()
