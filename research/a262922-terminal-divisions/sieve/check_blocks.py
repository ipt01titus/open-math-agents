"""Exact checks for the local A262922 division blocks, including every translate."""
from math import gcd, isqrt, log, exp
import argparse

def primes_to(n):
    flags = bytearray([1]) * (n + 1)
    flags[:2] = b'\0\0'
    for p in range(2, isqrt(n) + 1):
        if flags[p]:
            flags[p*p:n+1:p] = bytes((n-p*p)//p + 1)
    return [p for p in range(2,n+1) if flags[p]]

def extend_crt(k, modulus, residue, coprime_modulus):
    a = (residue-k) * pow(modulus,-1,coprime_modulus) % coprime_modulus
    return k + a*modulus, modulus*coprime_modulus

def build(length, cutoff):
    primes = primes_to(max(64, (length+3)**2))
    factors = [1] * (length+1)
    k, modulus = 0, 1
    support = []
    for p in primes:
        if p > length:
            break
        support.append(p)
        if p > cutoff:
            k, modulus = extend_crt(k,modulus,1,p)
            continue
        power = p
        while power <= length:
            for t in range(power,length+1,power):
                factors[t] *= p
            power *= p
        k, modulus = extend_crt(k,modulus,0,power)
    extras = iter(p for p in primes if p > length)
    for t in range(1,length+1):
        if factors[t] == 1:
            r = next(extras)
            factors[t] = r
            support.append(r)
            k, modulus = extend_crt(k,modulus,-t,r)
    product = 1
    for g in factors:
        product *= g
    q = product-1
    return k+modulus, modulus, q, factors, support

def extend_after_reset(j, stride, offset, steps):
    """Refine the stride to keep the following updates affine."""
    v,w,A = 0,1,1
    edges = []
    for t in range(1,steps+1):
        assert (v*j+w)%A == 0 and (v*stride)%A == 0
        det = w-v*t
        before = (v,w,A)
        if det:
            stride *= abs(det)
            g = gcd((v*j+w)//A, j+t)
            if g == 1:
                v,w = v+A, w+A*(t+offset)
            else:
                A *= g
        else:
            assert v > 0
            j += max(0,(A+1-j)//stride+1)*stride
            w,v,A = v//gcd(v,A),0,1
        edges.append((t,before,(v,w,A)))
    for h in (0,1,7,103):
        n = j+h*stride
        value = 1
        for t,(v,w,A),(v1,w1,A1) in edges:
            assert A*value == v*n+w
            g = gcd(value,n+t)
            value = value+n+t+offset if g == 1 else value//g
            assert A1*value == v1*n+w1
    return len(edges)

def verify(length, cutoff):
    k, modulus, q, factors, support = build(length,cutoff)
    remaining = q + 1
    # The affine forms are input + h*di and index + h*dm.
    for t in range(length,0,-1):
        g = factors[t]
        value, index = k*remaining, q*k-t
        di, dm = modulus*remaining, modulus*q
        assert gcd(value,index) == g and di%g == dm%g == 0
        # After dividing by g, a prime can simultaneously zero the two
        # forms only if it divides their determinant. Its prime factors
        # all occur in support because the unscaled determinant is M*F*t.
        a,b,v,w = value//g, index//g, di//g, dm//g
        det = a*w-b*v
        assert det*g*g == modulus*remaining*t
        for p in support:
            if det % p == 0:
                assert v%p == w%p == 0 and (a%p != 0 or b%p != 0)
                while det % p == 0:
                    det //= p
        assert det == 1
        for h in (0,1,7,103):
            assert gcd(value+h*di,index+h*dm) == g
        remaining //= g
    assert remaining == 1 and k > 1 and gcd(k,q*k) == k
    forward = extend_after_reset(q*k, q*modulus, length+6, length.bit_length())
    return (q*modulus).bit_length(), forward

if __name__ == '__main__':
    if not __debug__:
        raise SystemExit("Run without -O so the certificate checks are active.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--max-length',type=int,default=128)
    args = parser.parse_args()
    runs=steps=biggest=extensions=0
    for length in range(2,args.max_length+1):
        natural = min(length,max(2,int(exp(log(length)**0.5))))
        for cutoff in sorted({2,natural,isqrt(length),length}):
            bits, forward = verify(length,cutoff)
            biggest=max(biggest, bits)
            extensions+=forward
            steps+=length
            runs+=1
    print(f'{runs} constructions, {steps} exact affine gcd checks, largest stride {biggest} bits')
    print(f'{extensions} following transitions replayed on each of four translates')
