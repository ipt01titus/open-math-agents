"""Exact necessary-condition tests for a mixed affine tail of A262922.
Use Python 3.9+ with assertions enabled. No third-party libraries.
"""
from math import gcd
from hashlib import sha256


def reconstruct(r, M, Q):
    """Primitive (n,q) in [1,Q]^2 satisfying n = r*q mod M, or None."""
    assert M > 2*Q*Q and 0 <= r < M
    a, b, c, d = M, 0, r, 1
    while c > Q:
        t, rem = divmod(a, c)
        a, b, c, d = c, d, rem, b-t*d
    assert a > Q and 0 <= c <= Q and b*d <= 0 and d
    assert abs(a*d-b*c) == M
    assert (c-r*d) % M == 0 and (a-r*b) % M == 0
    if abs(d) > Q or not c or d < 0:
        return None
    h = gcd(c, d)
    n, q = c//h, d//h
    return (n, q) if (n-r*q) % M == 0 else None


def signed(R, M):
    """Return (-A mod M, number of steps) as soon as M divides G."""
    y = G = 1
    A = i = 0
    while G:
        i += 1
        g = gcd(i, y)
        if g == 1:
            y += i+R
            A = (A+G) % M
        else:
            y //= g
            G = (G*g) % M
    return (-A) % M, i


def crosscheck():
    trials = 0
    for Q in range(1, 21):
        for M in [2*Q**2+1, 2*Q**2+2, 1 << (2*Q**2).bit_length()]:
            table = {}
            for q in range(1, Q+1):
                for n in range(1, Q+1):
                    if gcd(q, M) == gcd(n, q) == 1:
                        r = n*pow(q, -1, M) % M
                        assert r not in table
                        table[r] = (n, q)
            for r in range(M):
                assert reconstruct(r, M, Q) == table.get(r)
                trials += 1
    print("Exhaustive small reconstruction checks", trials)
    # Independent reference, untruncated integers and all intermediate steps.
    count = 0
    for R in range(4, 101):
        y = G = 1
        A = 0
        for i in range(1, 1001):
            assert y <= 7*(i+R)
            g = gcd(y, i)
            if g > 1:
                G *= g
                y //= g
            else:
                y += R+i
                A += G
            if g % 2 == 0:
                M = G & -G
                if M.bit_length() <= 16:
                    assert signed(R, M) == (-A % M, i)
                    count += 1
    print("Untruncated prefix checks", count)


def experiment(first, last, bits):
    Q = 1 << bits
    M = 4*Q**2
    # For all these R, J >= 2^(R-9) >= 2^38.
    # B_J - v_2(J) >= J/(200 log2 J) >= 2^38/(200*38).
    assert first >= 47 and (2*bits+2)*200*38 <= 2**38
    digest = sha256()
    mx = total = 0
    hits = []
    for R in range(first, last+1):
        r, steps = signed(R, M)
        assert steps < 2**38
        mx, total = max(mx, steps), total+steps
        candidate = reconstruct(r, M, Q)
        digest.update(f"{R} {steps} {r:x}\n".encode("ascii"))
        if candidate:
            n, q = candidate
            if (R-7)*n < q < R*n:
                hits.append((R, n, q))
    print("R", first, "to", last, "q <= 2^"+str(bits))
    print("count", last-first+1, "steps", total, "maximum", mx)
    print("prefix SHA256", digest.hexdigest())
    print("survivors", len(hits))
    assert not hits, hits[:1]


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    crosscheck()
    experiment(7_500_001, 7_510_000, 512)
