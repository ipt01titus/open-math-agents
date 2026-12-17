"""Check the finite cases in A268084Parabola.md using integer arithmetic.

Usage: python3 A268084Parabola.py

Every binary factor is tested by its endpoint and midpoint prefix heights.
An abelian-square type is represented by the pair (zeros, ones) in a half.
No third-party dependencies are required.
"""


def prefix_heights(n):
    return [i * (n+i) // (4*n) for i in range(n+1)]


def square_types(heights):
    n = len(heights)-1
    types = set()
    for d in range(1, n//2+1):
        for start in range(n-2*d+1):
            ones = heights[start+d] - heights[start]
            if ones == heights[start+2*d] - heights[start+d]:
                types.add((d-ones, ones))
    return types


def check():
    ties = []
    for n in range(1, 276):
        f = prefix_heights(n)
        if f[0] != 0 or any(y-x not in (0, 1) for x, y in zip(f, f[1:])):
            raise ArithmeticError(("nonbinary increments", n))
        count = len(square_types(f))
        if count < n//4:
            raise ArithmeticError(("too few types", n, count))
        if count == n//4:
            ties.append(n)
    print("Verified every length from 1 through 275.")
    print("Lengths with equality", ties)


if __name__ == "__main__":
    check()
