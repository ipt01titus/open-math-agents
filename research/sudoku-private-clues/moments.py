"""Form exact squared strip bounds for fused horizontal and vertical filters."""

from math import comb, isqrt
from pathlib import Path
import sys


def upper_root(num, den):
    assert num >= 0 and den > 0
    q = isqrt(num // den)
    return q + (q * q * den < num)


def make(source, dest, policy, scale):
    with source.open() as inp, dest.open("w") as stream:
        for line in inp:
            v = list(map(int, line.split()))
            assert len(v) == 6000
            values = []
            for i in range(1000):
                s = i // 100
                G, F, B, A2, B2, C2 = v[6 * i : 6 * i + 6]
                assert 0 <= B <= F <= s * G
                if policy == "plain" or s == 0:
                    out = upper_root(G, scale * scale)
                else:
                    # Both strips use the same q for the shared clue count.
                    q = min(
                        80,
                        max(
                            4,
                            {"central": 24, "middle": 36, "dense": 50}[policy.removeprefix("pair-")]
                            + 4 * (s - 4),
                        ),
                    )
                    D = 100
                    num = (D * D + q * q) * (s * G + B) - 4 * q * D * F
                    den = (D * D - q * q) * s * scale * scale
                    if policy.startswith("pair-") and s >= 2:
                        num = (
                            (D * D + q * q) ** 2 * A2
                            - 4 * q * D * (D * D + q * q) * B2
                            + 8 * q * q * D * D * C2
                        )
                        den = comb(s, 2) * (D * D - q * q) ** 2 * scale * scale
                    out = upper_root(num, den)
                values.append(str(out))
            print(" ".join(values), file=stream)


if __name__ == "__main__":
    make(Path(sys.argv[1]), Path(sys.argv[2]), sys.argv[3], int(sys.argv[4]))
