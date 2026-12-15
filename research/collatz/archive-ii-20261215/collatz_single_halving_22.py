"""Verify an upper meeting time of k+22 on residue classes, for all k >= 7.

Requires Python 3 and NumPy. Run: python collatz_single_halving_22.py

Write n=2^k*u-1 with u odd, and r=3^(k-7)*u. After k odd shortcut
steps the state is 3^7*r-1. Exactly one halving follows iff r=1 mod 4.
For 1 <= d <= 7 the rival 2^(k-d)*u-1 reaches 3^(7-d)*r-1 in k-d
steps. Over each residue class modulo 2^22 all 22-step parity words
are fixed, so each endpoint is affine. Equality at two representatives
proves equality throughout the class. Counts below are unions over d.
The sole possible zero rival (k=d=7,u=1) stays at zero and cannot match.
"""
import numpy as np

STEPS = 22
PERIOD = 2 ** STEPS


def endpoint(values):
    for _ in range(STEPS):
        values = np.where(values % 2, (3 * values + 1) // 2, values // 2)
    return values


def main():
    certified = 0
    for base in range(0, PERIOD, 2 ** 16):
        residues = np.arange(base + 1, base + 2 ** 16, 4, dtype=np.int64)
        representatives = np.stack([residues, residues + PERIOD])
        # Every state is below (3^7 * 2^23 + 1) * (3/2)^22 < 2^48.
        target = endpoint(3 ** 7 * representatives - 1)
        matched = np.zeros(len(residues), dtype=bool)
        for d in range(1, 8):
            rival = endpoint(3 ** (7 - d) * representatives - 1)
            matched |= np.all(rival == target, axis=0)
        certified += int(matched.sum())
    print(f"{certified} / {PERIOD // 4}")
    assert certified == 137082


if __name__ == "__main__":
    main()
