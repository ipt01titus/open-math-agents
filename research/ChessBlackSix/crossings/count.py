"""Cross-check opening multiplicities in ordinary coordinates."""
import chess
from collections import Counter

replies = list(map(chess.Move.from_uci, ["g8f6", "e7e6", "b8c6", "d7d6"]))
board = chess.Board()
first = Counter()
prefix = Counter()
def visit(t):
    assert board.turn == chess.WHITE
    prefix[t] += 1
    assert not board.occupied_co[chess.WHITE] & (0xffffffff << 32)
    if t == 5:
        return
    for m in board.generate_legal_moves():
        if m.to_square >= 32:
            first[t] += 1
        else:
            board.push(m)
            assert board.is_legal(replies[t-1])
            board.push(replies[t-1])
            visit(t+1)
            board.pop()
            board.pop()

visit(1)
print("Turn | Histories without earlier crossings | First crossings")
for t in range(1,5):
    print(t, prefix[t], first[t])
print("No crossing after four White moves", prefix[5])
assert [first[i] for i in range(1, 5)] == [0,24,1002,32256]
assert prefix[5] == 217801
