"""Finite exact bounds for maximal odd-step positions at a specified first crossing."""
from decimal import Decimal, localcontext
from fractions import Fraction as F

LENGTH = 128
ODD = 72_057_431_991
STEPS = 114_208_327_604
PENALTY = F(2, 5)

def block_bounds():
    powers = [3**r for r in range(LENGTH)]
    base = [v.bit_length()-1 for v in powers]
    jumps = [F(2 << q, v) for q, v in zip(base, powers)]
    endpoints = sorted({F(1), F(2), *jumps})
    ceiling = F(0)
    floor = F(1)
    for left, right in zip(endpoints, endpoints[1:]):
        positions = [q + int(left >= jump) for q, jump in zip(base, jumps)]
        # Upper bound for score minus penalty per adjacent maximal pair.
        early = tight = F(0)
        # Lower bound from constructed words with at most two consecutive
        # maximal positions and both block boundaries one position early.
        lengths = {0: F(0)}
        for r, position in enumerate(positions):
            raw = F(1 << position, powers[r])
            hi, lo = raw/left, raw/right
            gap = r == 0 or position - positions[r-1] >= 2
            early, tight = (hi/2 + (max(early, tight) if gap else early),
                            hi + max(early, tight-PENALTY))
            new = {}
            for run, score in lengths.items():
                if run == 0 or gap:
                    new[0] = max(new.get(0, -1), score+lo/2)
                if run < 2 and r not in (0, LENGTH-1):
                    new[run+1] = score+lo
            lengths = new
        ceiling = max(ceiling, max(early,tight)/LENGTH)
        floor = min(floor, max(lengths.values())/LENGTH)
    return ceiling, floor

with localcontext() as ctx:
    ctx.prec = 100
    a, b = Decimal(2).ln(), Decimal(3).ln()
    g_lo = STEPS*F(a.next_minus()) - ODD*F(b.next_plus())
    g_hi = STEPS*F(a.next_plus()) - ODD*F(b.next_minus())
assert 0 < g_lo < g_hi < 1
# g < exp(g)-1 <= g/(1-g) in this range.
seed = 2**71
blocks, tail = divmod(ODD, LENGTH)
upper, lower = block_bounds()
required_pairs = (3*seed*g_lo - blocks*LENGTH*upper-tail)/PENALTY
assert required_pairs > 7_000_000_000
# Skip first block: use tight at positions r=0,1 and one early after that.
# The terminal tail can remain one early. Both parts have nonnegative score.
assert (blocks-1)*LENGTH*lower > 3*seed*g_hi/(1-g_hi)
print("Lower bound on adjacent maximal pairs:", 1+int(required_pairs))
print("Words with maximal runs of length only two can exceed the score threshold.")
