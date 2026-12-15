"""Exact check for one primitive shortcut cycle with minimum >= 2^71.

For x<2^k and p odd inputs in k steps, T^k(x) < 3^p + (3/2)^k.
Let V(Y) count cycle states below Y. Low-p words inject into V(2^(k-1))
because T permutes the cycle. Every remaining word gives at most one x
below 2^k. Thus a binomial tail bounds V(2^k)-V(2^(k-1)).

Sum 2^(1-k) times these tails. This bounds the sum of reciprocals of
all distinct cycle states. The cycle identity sum(1/T(x)) = sum(1/x)
bounds the odd-state part by 3/4 of that sum. The cycle product then
bounds L*ln(2)-p*ln(3) by 1/4 of the all-state sum.
"""
from fractions import Fraction
from math import comb

cutoff = 1024
reciprocal_bound = Fraction(0)
for k in range(72, cutoff):
    # First p for which the endpoint bound might exceed 2^(k-1).
    p = 0
    while (3**p << k) + 3**k <= 1 << (2*k - 1):
        p += 1
    term = comb(k, p)
    count = term
    for j in range(p, k):
        term = term * (k-j) // (j+1)
        count += term
    reciprocal_bound += Fraction(count, 1 << (k-1))

# For k>=1024 and p<=5k/8 each endpoint term is at most 2^(k-2).
assert 4 * 243**128 <= 256**128
assert 4 * 3**cutoff <= 4**cutoff
# A binomial moment at 5/3 bounds the remaining fraction by (63/64)^k.
assert 4**8 * 64**8 < 3**3 * 5**5 * 63**8
reciprocal_bound += 128 * Fraction(63, 64)**cutoff
gap_bound = reciprocal_bound / 4
assert gap_bound < Fraction(248, 1000)
print("Cycle log-gap upper bound:", float(gap_bound))
