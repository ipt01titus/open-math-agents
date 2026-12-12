"""Finite exceptions for the integral projection of a constant-q block.
Python 3.9 or later, standard library only. All calculations are exact.
"""
from math import gcd


def require(condition):
    if not condition:
        raise ArithmeticError("projection certificate failed")


def advance(x, i, offset):
    g = gcd(x, i)
    return x + i + offset if g == 1 else x // g


def center_values(offset):
    # At -40, y=(R-41)*s-w, with 0<s<6 and -1<=w<36.
    lower = -6 * (41 - offset) - 36
    upper = 1
    outputs = set()
    for initial in range(lower, upper + 1):
        y = initial
        for i in range(-40, 0):
            y = advance(y, i, offset)
        outputs.add(y)
    return sorted(outputs)


def first_divisor(offset, prime):
    y = 1
    for i in range(1, 26):
        if gcd(y, i) % prime == 0:
            return i
        y = advance(y, i, offset)
    raise ArithmeticError("missing forced divisor")


def integer_obstruction(offset, numerator):
    y = 1
    for i in range(1, 26):
        g = gcd(y, i)
        if g == 1:
            numerator += 1
        elif numerator % g:
            return i
        else:
            numerator //= g
        if numerator >= 6:
            return i
        y = advance(y, i, offset)
    raise ArithmeticError("integer numerator survived")


def main():
    for offset in range(4, 8):
        values = center_values(offset)
        require(min(values) >= 2)
        hits = [first_divisor(offset, prime) for prime in (2, 3, 5)]
        print(f"R={offset} possible y0 {values}, first hits for 2,3,5 {hits}")
    for offset in range(4, 13):
        steps = [integer_obstruction(offset, n) for n in range(1, 6)]
        require(max(steps) <= 8)
        print(f"R={offset} integer starts 1..5 fail by steps {steps}")


if __name__ == "__main__":
    main()
