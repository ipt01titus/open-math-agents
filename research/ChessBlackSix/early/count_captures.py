"""Cross-check captures.cpp on standard, unreflected python-chess boards."""
from count_early import count
import chess
import sys

data = count()
required = {}
for turn in (3, 4, 5):
    for square in chess.SQUARE_NAMES:
        number = data[turn, square]
        if number:
            required[turn, chess.square_mirror(chess.parse_square(square))] = number
    assert sum(n for (t, _), n in required.items() if t == turn) == data[turn, "other"]

observed = {}
with open(sys.argv[1]) as log:
    for line in log:
        fields = line.split()
        assert fields[0::2] == ["Turn", "target", "piece", "first", "second", "local", "reuse", "unverified"]
        turn, target, piece, n, _, _, _, failed = map(int, fields[1::2])
        assert not failed and piece == -1 and (turn, target) not in observed
        observed[turn, target] = n
assert observed == required
print("All", len(observed), "capture groups match.", sum(observed.values()), "first entries.")

print("Rxe6 first entries on turns 3, 4 and 5", [data[t, "rook-e6"] for t in (3, 4, 5)])

