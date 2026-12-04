"""Refine any class of lower indices r modulo 2^m to a Collatz transfer.

X_r = 3^(6r+5)-1.  The returned progression synchronizes X_r and X_(r+1).
The certificate checker uses small representatives and the exact affine
lifting formula, even when the actual exponent is too large to expand.
"""
from argparse import ArgumentParser


def trace(z, steps):
    odds = 0
    for _ in range(steps):
        if z % 2:
            z = (3*z + 1) // 2
            odds += 1
        else:
            z //= 2
    return z, odds


def steered_class(s, c):
    """Synchronize x and 3^s*x+c on one binary class of x."""
    history = []
    while s or c:
        if s:
            power = 3**s
            low_bit = (power-1) & -(power-1)
            if c % 2:
                width, residue = 1, 1
                s -= 1
                c = (c - power//3) // 2
            elif c % (2*low_bit) == 0:
                width, residue = 1, 1
                c = (3*c + 1 - power) // 2
            else:
                width, residue = 1, 0
                c //= 2
        elif abs(c) == 1:
            width, residue = 3, 4 if c == 1 else 5
            c = 0
        elif c % 2 == 0:
            width, residue = 1, 0
            c //= 2
        elif c % 4 == 1:
            width, residue = 2, 1
            c = (3*c + 1) // 4
        else:
            width, residue = 2, 2
            c = (3*c - 1) // 4
        endpoint, odds = trace(residue, width)
        history.append((width, residue, endpoint, 3**odds))
    length, wanted = 0, 0
    for width, residue, endpoint, slope in reversed(history):
        modulus = 1 << length
        lifted = (wanted-endpoint) * pow(slope, -1, modulus) % modulus
        wanted = residue + (lifted << width)
        length += width
    return length, wanted


def refine_pair(x, bits, s, c):
    """Refine x modulo 2^bits so that x and 3^s*x+c meet uniformly."""
    x %= 1 << bits
    a, p = trace(x, bits)
    b, q = trace(3**s*x+c, bits)
    q += s
    if p > q:
        a, b, p, q = b, a, q, p
    extra, needed = steered_class(q-p, b-3**(q-p)*a)
    modulus = 1 << extra
    parameter = (needed-a) * pow(3**p, -1, modulus) % modulus
    return x + (parameter << bits), bits+extra


def check(index, clock):
    """Verify the uniform equality on the whole exponent progression."""
    modulus = 1 << clock
    x = (pow(3, 6*index+5, modulus) - 1) % modulus
    a, p = trace(x, clock)
    b, q = trace(729*x+728, clock)
    return a == b and p == q+6


def refine(m, index):
    if m < 0:
        raise ValueError("The binary precision must be nonnegative")
    index %= 1 << m
    prefix = m+3
    x = (pow(3, 6*index+5, 1 << prefix) - 1) % (1 << prefix)
    target, clock = refine_pair(x, prefix, 6, 728)
    extra = clock-prefix
    for bit in range(m, m+extra):
        new_modulus = 1 << (bit+4)
        if (pow(3, 6*index+5, new_modulus) - 1 - target) % new_modulus:
            index += 1 << bit
    if not check(index, clock):
        raise ArithmeticError("The affine certificate did not verify")
    return index, m+extra, clock


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("m", type=int)
    parser.add_argument("lower_index", type=int)
    args = parser.parse_args()
    index, bits, clock = refine(args.m, args.lower_index)
    print(f"lower index r = {index} mod 2^{bits}; meeting clock = {clock}")
