"""Verify the finite inequalities in the per-grid lower bound using exact arithmetic."""
from fractions import Fraction
from itertools import combinations_with_replacement, permutations
from math import ceil, prod

GRID_COUNT = 6670903752021072936960


def transversal_counts():
    transversals = [sum(1 << (3*r+c) for r, c in enumerate(p)) for p in permutations(range(3))]
    maxima = [0]*10
    for clues in range(512):
        n = clues.bit_count()
        maxima[n] = max(maxima[n], sum(not (clues & t) for t in transversals))
    return maxima


def smallest_component_products():
    # Component sizes count occurrences of ONE of the two digits.
    products = [0]
    for n in range(1, 5):
        products.append(min(prod(p) for p in combinations_with_replacement(range(2, 10), n)
                            if sum(p) == 9))
    return products


def verify():
    maxima = transversal_counts()
    products = smallest_component_products()
    assert maxima == [6, 4, 3, 2, 2, 1, 1, 0, 0, 0]
    assert products == [0, 9, 14, 20, 24]
    by_largest = []
    for largest in range(1, 5):
        worst = Fraction(0)
        # When even the largest number of components is one, all eight
        # digits tie. Otherwise permit every multiplicity of the maximum.
        for ties in ([8] if largest == 1 else range(1, 9)):
            for top in combinations_with_replacement(range(largest, 7), ties):
                eligible = top.count(largest)
                if eligible == 0:
                    continue
                for other in combinations_with_replacement(range(1, 7), 8-ties):
                    if sum(top) + sum(other) < 17:
                        continue
                    numerator = eligible*prod(maxima[k] for k in top+other)
                    denominator = ties*products[largest]*maxima[largest]*6**7
                    worst = max(worst, Fraction(numerator, denominator))
        by_largest.append(worst)
    assert by_largest == [Fraction(10,19683), Fraction(1,1701), Fraction(2,3645), Fraction(4,6561)]
    worst = max(by_largest)
    assert worst == Fraction(4, 6561)
    per_missing_digit = ceil(1/worst)
    per_grid = 9*per_missing_digit
    assert (per_missing_digit, per_grid) == (1641, 14769)
    print("Maximum containment probability:", worst)
    print("Minimum per omitted digit:", per_missing_digit)
    print("Minimum per grid:", per_grid)
    print("Minimum overall:", per_grid*GRID_COUNT)


if __name__ == "__main__":
    verify()
