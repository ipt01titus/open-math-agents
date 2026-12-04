"""Construct convergent blocks and their 6n+1 companions in any binary class.

Output is an exact formula. The common endpoint can have far too many bits
to expand, even when its exponent and the certificate fit on one line.
"""
from argparse import ArgumentParser

from collatz_refine import refine_pair, trace


def power_residue(target, p):
    """Find e and its period with 2^e = target modulo 3^(p+1)."""
    if target % 3 == 0:
        raise ValueError("A power of two is a unit modulo 3")
    e = 0 if target % 3 == 1 else 1
    modulus, period = 3, 2
    for _ in range(p):
        modulus *= 3
        for digit in range(3):
            candidate = e + digit*period
            if pow(2, candidate, modulus) == target % modulus:
                e = candidate
                break
        else:
            raise ArithmeticError("Ternary lifting failed")
        period *= 3
    return e, period


def block_cylinder(length, bits, residue, minimum=1):
    """Return seed, clock, endpoint and odd count for one synchronized class."""
    if length <= 0 or bits < 0:
        raise ValueError("Use a positive block length and nonnegative precision")
    seed = residue % (1 << bits)
    clock = bits
    forms = [(s, c) for i in range(length) for s, c in ((0, i), (2, 9*i+2))]
    for s, c in forms:
        seed, clock = refine_pair(seed, clock, s, c)

    spacing = 1 << clock
    seed += max(0, (max(1, minimum)-seed + spacing-1)//spacing) * spacing
    seed += ((2-seed) * pow(spacing, -1, 3) % 3) * spacing
    endpoint, odds = trace(seed, clock)
    for s, c in forms:
        partner, partner_odds = trace(3**s*seed+c, clock)
        if partner != endpoint or partner_odds+s != odds:
            raise ArithmeticError("The affine certificate did not verify")

    return seed, clock, endpoint, odds


def block_family(length, bits, residue, minimum=1):
    """Return seed, B, b, p, e, P for the infinite family in the CLI formula."""
    seed, clock, endpoint, odds = block_cylinder(length, bits, residue, minimum)
    e, period = power_residue(endpoint, odds)
    required = max(3, endpoint.bit_length())
    if e < required:
        e += ((required-e + period-1)//period)*period
    return seed, clock, endpoint, odds, e, period


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("length", type=int)
    parser.add_argument("bits", type=int)
    parser.add_argument("residue", type=int)
    parser.add_argument("--minimum", type=int, default=1)
    args = parser.parse_args()
    seed, B, b, p, e, period = block_family(
        args.length, args.bits, args.residue, args.minimum)
    print(f"E = {e} + {period}*j, j = 0,1,2,...")
    print(f"x = {seed} + 2^{B} * (2^E - {b}) / 3^{p}")
    print(f"The {args.length} consecutive starts reach 2^E at shortcut {B}.")
    print(f"Their 6n+1 companions reach it at shortcut {B+1}.")
    print(f"All first reach 1 at ordinary step {B+p} + E.")
