"""Independent, deterministic cross-check using chess 1.11.2."""
from collections import Counter
import random
import subprocess
import chess

random.seed(100601)
counts = Counter()
test = subprocess.Popen(["./audit"], stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                        text=True)


def survive(board, d):
    """False iff the attacking side has a forced mate through its d-th move."""
    for attack in board.legal_moves:
        if d == 1 and not board.gives_check(attack):
            continue
        board.push(attack)
        if d == 1:
            win = board.is_checkmate()
        else:
            win = not board.is_stalemate()
            for reply in board.legal_moves:
                board.push(reply)
                can = survive(board, d - 1)
                board.pop()
                if can:
                    win = False
                    break
        board.pop()
        if win:
            return False
    return True


def verify(b, d=1):
    assert b.is_valid() and b.turn == chess.BLACK
    cells = "".join(str(b.piece_at(i) or ".") for i in range(64))
    rights = sum(1 << i for i, sq in enumerate((0, 7, 56, 63))
                 if b.castling_rights & (1 << sq))
    ep = -1 if b.ep_square is None else b.ep_square
    print(d, cells, ep, rights, file=test.stdin, flush=True)
    actual, local, skip, *moves = test.stdout.readline().strip().split()
    legal = list(b.legal_moves)
    assert sorted(moves) == sorted(m.uci() for m in legal), b.fen()
    expected = survive(b, d)
    assert bool(int(actual)) == expected, (b.fen(), d, expected)
    assert not int(local) or expected
    counts[f"depth {d}"] += 1
    counts[f"local {d}"] += int(local)
    counts[f"pass {d}"] += int(skip)
    counts["can force mate"] += int(not expected)
    counts["moves"] += len(legal)
    counts["promotions"] += sum(bool(m.promotion) for m in legal)
    counts["castlings"] += sum(b.is_castling(m) for m in legal)
    counts["en passant"] += sum(b.is_en_passant(m) for m in legal)


def root():
    board = chess.Board()
    board.turn = chess.BLACK
    return board


for fen in ("r3k2r/8/8/8/8/8/8/R3K2R b KQkq - 0 1",
            "4k3/8/8/8/3pP3/8/8/4K3 b - e3 0 1",
            "4k3/8/8/8/8/4K3/4p3/8 b - - 0 1",
            "4k3/8/8/8/8/8/5q2/7K b - - 0 1"):
    verify(chess.Board(fen))

for game in range(110):
    board = root()
    for ply in range(100):
        if ply % 2 == 0:
            verify(board)
        moves = list(board.legal_moves)
        if not moves:
            break
        board.push(random.choice(moves))

for trial in range(120):
    board = root()
    for uci in ("b1c3", "d2d3", "c1e3", "d1d2", "g1f3", "a1c1"):
        options = list(board.legal_moves)
        if not options:
            break
        board.push(random.choice(options))
        if chess.Move.from_uci(uci) not in board.legal_moves:
            board.pop()
            break
        board.push_uci(uci)
    verify(board, 2)
    if trial < 18:
        verify(board, 3)

test.stdin.close()
assert test.wait() == 0
for key in sorted(counts):
    print(key, counts[key])
