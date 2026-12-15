"""Bounds on the relative density of odd multiples of 3 whose first shortcut
iterate y=(3n+1)/2 is ever visited from a positive start below n.

Write y=5+9u. An inverse word of length h and a odd inverses ends at
(2**h*y-c)/3**a. Its legality condition is exactly one residue for y modulo
3**a. At fixed finite cutoffs, slope comparison for large n selects words
with 2*3**a > 3*2**h. The sole equality word of that gain is the one odd
inverse returning n. Count only first crossings of the strict inequality.

The computation below bounds ternary residue masses. Passage to unbounded
visitor times in natural density uses the long-arrival estimate (3) in §8 of
https://rstation.ai/problems/collatz/papers/177/v1 . A least visitor's path
never falls below that visitor. The original targets here grow linearly with
n and form one arithmetic progression, so the estimate also applies after
restricting to these targets; the fixed density normalization is harmless.

Run with Python 3 (standard library). Assertions verify outward bounds.
"""
from collections import defaultdict
from fractions import Fraction

ODD_LIMIT = 20
CLOCK_LIMIT = 1024


def crosses(clock, odds):
    return 2 * 3**odds > 3 * 2**clock


def residue_mass():
    classes = [set() for _ in range(ODD_LIMIT + 1)]

    def visit(clock, odds, offset):
        if crosses(clock, odds):
            modulus = 3**odds
            residue = offset * pow(2**clock, -1, modulus) % modulus
            if residue % 9 == 5:
                classes[odds].add((residue - 5) // 9)
            return
        left = ODD_LIMIT - odds
        if not crosses(clock + left, ODD_LIMIT):
            return
        visit(clock + 1, odds, 2 * offset)
        visit(clock + 1, odds + 1, 2 * offset + 3**odds)

    visit(0, 0, 0)
    mass = Fraction()
    for a in range(2, ODD_LIMIT + 1):
        classes[a] = {
            u for u in classes[a]
            if all(u % 3**(i-2) not in classes[i] for i in range(2, a))
        }
        mass += Fraction(len(classes[a]), 3**(a-2))
    return mass


def remaining_word_mass():
    # Keep the known digits of y until the first two odd inverses consume
    # them. Beyond that point each complete word with a odd steps has mass
    # 3**(2-a) on y=5 mod 9. Summing can overcount overlapping classes.
    states = {(0, 5): 1}
    mass = Fraction()
    for clock in range(1, CLOCK_LIMIT + 1):
        following = defaultdict(int)
        for (odds, residue), count in states.items():
            modulus = 3**max(0, 2-odds)
            following[odds, 2*residue % modulus] += count
            if modulus > 1 and residue % 3 != 2:
                continue
            child = (2*residue-1)//3 % (modulus//3) if modulus > 1 else 0
            new_odds = odds + 1
            if crosses(clock, new_odds):
                if new_odds > ODD_LIMIT:
                    mass += Fraction(count, 3**(new_odds-2))
            else:
                following[new_odds, child] += count
        states = following

    # For gains >3/2, each word weighs <=6*2**(-clock).
    # At least (5/8)*clock odds are necessary since 3**5<2**8.
    # Exponential Markov with parameter 5/3 bounds the binomial tail
    # by (97/100)**clock.
    assert Fraction(4, 3)**8 / Fraction(5, 3)**5 < Fraction(97, 100)**8
    return mass + 200 * Fraction(97, 100)**(CLOCK_LIMIT + 1)


if __name__ == "__main__":
    lower = residue_mass()
    upper = lower + remaining_word_mass()
    assert lower == Fraction(8402114, 387420489)
    assert upper < Fraction(26530, 1000000)
    print("Exact finite-cutoff density:", lower)
    print("Conditional on paper 177, all-clock density enclosed by:", float(lower), float(upper))
