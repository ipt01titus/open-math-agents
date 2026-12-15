"""Compare the supplementary eighth-center witnesses with the prior lift list."""
import sys

if not __debug__:
    raise RuntimeError("Run with assertions enabled")
remaining = set(range(7_500_001, 10_000_001))
with open(sys.argv[1]) as f:
    for line in f:
        a, c = map(int, line.split())
        remaining.remove(a)
        assert a-c == 1 << ((a-6).bit_length()-1)
assert len(remaining) == 543
with open(sys.argv[2]) as f:
    for line in f:
        a, r, C, K, E = map(int, line.split())
        remaining.remove(a)
assert len(remaining) == 77
print("Transfer exceptions remaining", len(remaining))
