"""Deterministic affine filters isolating each member of any bounded-size solution set."""

from scan_permutation_text import serialized
from scan_unique_isolation import compile_isolated


def remainder(a, b):
    """Polynomial remainder over F2; integers are coefficient vectors."""
    while a and a.bit_length() >= b.bit_length():
        a ^= b << (a.bit_length() - b.bit_length())
    return a


def irreducible(degree):
    if degree < 1:
        raise ValueError("positive extension degree required")
    for candidate in range(1 << degree, 2 << degree):
        if all(remainder(candidate, divisor) for divisor in range(2, 1 << (degree // 2 + 1))):
            return candidate
    raise AssertionError("no irreducible polynomial found")


def multiply(a, b, modulus):
    product = 0
    while b:
        if b & 1:
            product ^= a
        a <<= 1
        b >>= 1
    return remainder(product, modulus)


def field(n, cap):
    if n < 1 or cap < 1:
        raise ValueError("n and the solution bound must be positive")
    degree = max(1, ((n - 1) * (cap - 1)).bit_length())
    return degree, irreducible(degree)


def masks_for_point(n, degree, modulus, point):
    """Binary rows of x -> sum x_i point^i in the polynomial basis."""
    masks = [0] * degree
    coefficient = 1
    for i in range(n):
        for j in range(degree):
            if coefficient & (1 << j):
                masks[j] |= 1 << i
        coefficient = multiply(coefficient, point, modulus)
    return masks


def deterministic_queries(n, cap, clauses):
    """Yield zero/one promise queries. For a nonempty set of size <= cap one is unique."""
    degree, modulus = field(n, cap)
    q = 1 << degree
    for point in range(q):
        masks = masks_for_point(n, degree, modulus, point)
        for target in range(q):
            rows = [(mask, (target >> j) & 1) for j, mask in enumerate(masks)]
            tables, _ = compile_isolated(n, clauses, rows)
            yield serialized(tables)
