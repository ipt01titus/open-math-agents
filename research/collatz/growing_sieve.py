"""Count starts left by the two-odd-source test in CollatzExcursionBarrier.lean."""

import argparse


def least_two_odd(d):
    """Least positive source reaching the even target 2*d using up to two odd moves."""
    residue = d % 9
    if residue == 8:
        return (4 * d - 5) // 9
    if residue == 4:
        return (8 * d - 5) // 9
    if residue % 3 == 2:
        return (2 * d - 1) // 3
    if residue % 3 == 1:
        return (4 * d - 1) // 3
    return 2 * d


def survives(n, floor):
    """Use the least H >= floor with n <= 2^(3^(H+3))."""
    binary_exponent = (n - 1).bit_length()
    exponent_limit = 27
    horizon = 0
    while exponent_limit < binary_exponent:
        exponent_limit *= 3
        horizon += 1
    last = 2 * max(floor, horizon) + 1
    y = n
    for _ in range(last + 1):
        if y < n:
            return False
        if y % 2:
            y = 3 * y + 1
        else:
            d = y // 2
            if least_two_odd(d) < n:
                return False
            y = d
    return True


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("limit", type=int, help="inclusive upper bound")
    parser.add_argument("--floor", type=int, default=64, help="minimum H (default 64)")
    args = parser.parse_args()
    if args.limit < 2 or args.floor < 0:
        parser.error("limit must be at least 2 and floor must be nonnegative")
    count = 0
    first = []
    for n in range(2, args.limit + 1):
        if survives(n, args.floor):
            count += 1
            if len(first) < 10:
                first.append(n)
    print(f"Tested {args.limit - 1} starts from 2 through {args.limit}.")
    print(f"Survivors: {count}. First survivors: {first}")


if __name__ == "__main__":
    main()
