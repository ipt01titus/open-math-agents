"""Finite tests for the path-counting argument. Python 3.9 or later.

Small cutoffs deliberately exercise the exceptional branches. These tests
only check the combinatorial ingredients, not the existence of affine tails.
"""
from collections import Counter
from itertools import combinations
from math import gcd, prod


def require(condition):
    if not condition:
        raise ArithmeticError("path check failed")


def small_and_large(z, N):
    remaining = abs(z)
    require(0 < remaining < N*N)
    for d in range(2, N+1):
        while remaining % d == 0:
            remaining //= d
    if remaining != 1:
        require(remaining > N)
        require(all(remaining % d for d in range(2, N+1)))
    return abs(z)//remaining, remaining


def encodings(p, R, W, N):
    require(p <= N and R+W < N)
    signatures = set()
    counts = Counter()

    def walk(i, z, start, bit, exceptions, used):
        if i > W:
            signature = start, bit, exceptions
            require(signature not in signatures)
            signatures.add(signature)
            counts[len(exceptions)] += 1
            return
        if z % p == 0 or abs(z) >= N*N:
            return
        little, big = small_and_large(z, N)
        small_gcd = gcd(little, abs(i))
        for take in (False, True):
            if take and (big == 1 or big in used):
                continue
            g = small_gcd * (big if take else 1)
            require(z % g == 0)
            nxt = z//g if g > 1 else z+p*(R+i)
            walk(i+1, nxt, start, take if i == 0 else bit,
                 exceptions + ((i,) if take and i != 0 else ()),
                 used | {big} if take else used)

    for z in range(-42*p+1, p):
        walk(-R, z, z, False, (), set())
    require(counts[0] and counts[1])
    for k, count in counts.items():
        require(count <= 86*p*(R+W)**k)
    return dict(sorted(counts.items()))


def check_spacing():
    # Exhaustively vary the offset constraints and progression step.
    # A and S share all primes above N that divide S, just as in the proof.
    N, K = 7, 3
    X = N**K
    tests = 0
    for step in (1, 2, 11, 13, 17, 143):
        for start in range(1, 24):
            for k in range(1, K+1):
                for shifts in combinations((-2, -1, 1, 2, 3), k):
                    primes = (11, 13, 17)[:k]
                    params = [a for a in range(X) if all(
                        ((start+a)*step+i) % ell == 0
                        for i, ell in zip(shifts, primes))]
                    require(len(params) <= X//N**k)
                    if params:
                        require(all((a-params[0]) % prod(primes) == 0 for a in params))
                    tests += 1
    return tests


def check_sync():
    # Small positive slope numerators with arbitrary words of additions
    # and exact divisions. Keep enough divisor mass for uniqueness.
    tests = 0
    for q in (3, 5, 7, 11, 15, 21, 35):
        words = {}
        for start in range(1, 6*q):
            if gcd(start, q) != 1:
                continue
            states = [(start, 1, ())]
            while states:
                n, scale, word = states.pop()
                if scale > 6*q:
                    require(words.setdefault(word, start) == start)
                    tests += 1
                    continue
                if len(word) == 10:
                    continue
                if n+q < 6*q:
                    states.append((n+q, scale, word+(1,)))
                for g in (2, 3, 4, 5, 7):
                    if n % g == 0:
                        states.append((n//g, scale*g, word+(g,)))
    require(tests > 0)
    return tests


if __name__ == "__main__":
    for case in [(3, 8, 8, 17), (7, 4, 11, 19), (11, 7, 9, 23)]:
        print("encodings by number of exceptions", case, encodings(*case))
    print("spacing tests", check_spacing())
    print("synchronization tests", check_sync())
