"""Pay all proper Boolean extensions of antichain hits at once."""

from functools import lru_cache
from math import comb


@lru_cache(maxsize=None)
def extension_numerator(f, j, h):
    d = 54 - f
    return sum(comb(d, k) * comb(f, h - k) for k in range(max(j, h - f), min(d, h) + 1))


@lru_cache(maxsize=50000)
def full_payment(R, f, j, h):
    # The caller only asks about nonempty layers j. Integer rounding is down.
    return R[j] * extension_numerator(f, j, h) // comb(54 - f, j)
