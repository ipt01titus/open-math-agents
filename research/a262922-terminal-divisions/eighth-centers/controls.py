"""Positive controls for signed windows. These are formal paths, not counterexamples."""
from math import gcd


def require(b):
    if not b:
        raise ArithmeticError("invalid control")


def line(R, m):
    if R == 2:
        return (1, -2) if m % 2 else (2, -2)
    require(R == 3)
    return [(4, -2), (2, -3), (3, -3), (1, -2), (2, -1), (3, -1)][(m-4) % 6]


def test(R, r, C, start, stop):
    # Choose the phase modulo 6. The parity of m=B-R+j is that of C+j.
    B = next(b for b in range(6) if (8*b-r) % 3 == 0 and (b-R-C) % 2 == 0)
    for j in range(start, stop+1):
        m, t = B-R+j, 8*j+r
        i = t-8*R
        s, a = line(R, m)
        sn, an = line(R, m+1)
        y, yn = s*i+8*a, sn*(i+8)+8*an
        require(y and 6*min(t-48, 0)-48 < y < 6*max(t-8, 0))
        x = (s*m+a) % 2
        xn = (sn*(m+1)+an) % 2
        f = gcd(abs(i), abs(y))
        M = (C+3*j) & -(C+3*j)
        h = 2 if not x and M > 1 else 1
        g = f*h
        require(y % g == 0)
        if g == 1:
            require(yn == y+t and xn == (x+R+C+j) % 2 and sn == s+1)
        else:
            require(yn*g == y and sn*g == s)
            if h == 1:
                require(xn == x)
            if h < M:
                require(xn == 1)
    return stop-start+1


if __name__ == "__main__":
    for R in (2, 3):
        n = sum(test(R, r, C, -12, 12000) for r in (3, 5)
                for C in range(-7, 8) if C % 3)
        print("control", R, "valid transitions", n)
