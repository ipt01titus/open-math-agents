"""Find synchronized positive predecessors of a prescribed Collatz target."""
from argparse import ArgumentParser

from collatz_blocks import block_cylinder, power_residue


def shortest_pair(target):
    """Return the lower start and exact minimum common ordinary first-hit time."""
    if target <= 0 or target % 3 == 0:
        raise ValueError("The target must be positive and prime to 3")
    if target in (1, 2, 4):
        return 20, {1: 7, 2: 6, 4: 5}[target]
    if target % 6 == 4:
        return 8*(target//6) + 4, 3
    if target % 3 == 2:
        return 8*(target//3) + 4, 4
    return 32*(target//6) + 4, 5


def target_block(length, bits, residue, target, factor=1):
    """Return a symbolic origin, its clock and a budget independent of target.

    For seed, B, w, p, e, limit, the lower start is
    seed + 2**B * (target * 2**e - w) // 3**p. All first hits of target
    occur at ordinary time B + p + e. Increasing e by 2*3**p retains
    the target and residues, with a correspondingly later first hit.
    """
    if target <= 0 or target % 3 == 0:
        raise ValueError("The target must be positive and prime to 3")
    if factor < 0:
        raise ValueError("The lower-bound factor must be nonnegative")
    seed, clock, endpoint, odds = block_cylinder(length, bits, residue)
    slope = 3**odds
    modulus = 3*slope
    ordinary_clock = clock + odds
    threshold = endpoint + slope*(factor + (1 << ordinary_clock) + 1)
    min_exp = (threshold-1).bit_length()
    exponent, period = power_residue(endpoint*pow(target, -1, modulus), odds)
    exponent = min_exp + (exponent-min_exp) % period
    if target*pow(2, exponent, modulus) % modulus != endpoint % modulus:
        raise ArithmeticError("The target lift did not verify")
    limit = ordinary_clock + min_exp + period - 1
    return seed, clock, endpoint, odds, exponent, limit


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("target", type=int)
    parser.add_argument("--length", type=int, default=1)
    parser.add_argument("--bits", type=int, default=0)
    parser.add_argument("--residue", type=int, default=0)
    parser.add_argument("--factor", type=int, default=1)
    options = parser.parse_args()
    if options.target <= 0:
        parser.error("Choose a positive target")
    if options.target % 3 == 0:
        print("Its only positive predecessors are the target times a power of two.")
        raise SystemExit(0)
    smaller, first = shortest_pair(options.target)
    print(f"Fastest unrestricted adjacent pair: {smaller}, {smaller+1}; first hit at {first}.")
    try:
        seed, B, w, p, e, limit = target_block(
            options.length, options.bits, options.residue, options.target, options.factor)
    except ValueError as error:
        parser.error(str(error))
    print(f"Block with 6n+1 companions: x = {seed} + 2^{B} * ({options.target}*2^{e} - {w}) / 3^{p}")
    print(f"Common first visit at ordinary step {B+p+e}. Uniform budget {limit}.")
