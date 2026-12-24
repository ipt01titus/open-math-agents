"""Cross-check early.cpp groups with python-chess 1.11.2, normal coordinates."""
from collections import Counter
import sys
import chess

REPLIES = ["b8c6", "d7d6", "c8e6", "g8f6"]
ZONE = chess.BB_ALL ^ 0xffffffff


def group(board, move):
    target = chess.square_name(move.to_square)
    if board.is_capture(move):
        return 4 if target in {"d6", "h7"} else "other"
    piece = board.piece_at(move.from_square).symbol()
    if piece == "P":
        return "pawn"
    if target in {"d7", "e6", "f6"}:
        return 3
    if piece == "N":
        if target in {"e5", "g5", "h6"}:
            return {"e5": 5, "g5": 6, "h6": 7}[target]
        if target in {"a6", "g6", "d5", "f5"}:
            return 2
        assert target in {"a5", "b5", "c5", "h5", "b6"}
    elif piece in {"B", "Q"}:
        if target in {"a5", "h5", "g6"}:
            return 2
        assert target in {"a6", "b6", "h6", "b5", "c5", "d5", "e5", "f5", "g5"}
    elif piece == "R":
        assert target[1] == "5" or target in {"a6", "b6", "g6", "h6"}
    else:
        assert piece == "K" and target in {"b5", "g5"}
    return 1


def count():
    board = chess.Board()
    memo = {}

    def visit(turn):
        key = turn, board._transposition_key()
        if key in memo:
            return memo[key]
        tally = Counter()
        if turn >= 3:
            for move in board.generate_legal_moves(to_mask=ZONE):
                category = group(board, move)
                tally[turn, "total"] += 1
                tally[turn, category] += 1
                if category == "other":
                    tally[turn, chess.square_name(move.to_square)] += 1
                    if move.to_square == chess.E6 and board.piece_type_at(move.from_square) == chess.ROOK:
                        tally[turn, "rook-e6"] += 1
        if turn <= len(REPLIES):
            response = chess.Move.from_uci(REPLIES[turn-1])
            for move in board.generate_legal_moves(to_mask=0xffffffff):
                board.push(move)
                assert board.is_legal(response)
                board.push(response)
                tally.update(visit(turn + 1))
                board.pop()
                board.pop()
        memo[key] = tally
        return tally

    return visit(1)


if __name__ == "__main__":
    data = count()
    required = {}
    print("White turn | total | pawn | batches 1–7 | other captures")
    for turn in (3, 4, 5):
        row = [data[turn, k] for k in range(1, 8)]
        total = data[turn, "total"]
        assert sum(row) + data[turn, "pawn"] + data[turn, "other"] == total
        print(turn, total, data[turn, "pawn"], *row, data[turn, "other"], sep=" ")
        print("  Other targets", " ".join(
            f"{s}={data[turn, s]}" for s in chess.SQUARE_NAMES if data[turn, s]
        ))
        for batch, n in enumerate(row, start=1):
            if n:
                required[turn, batch] = n
    if len(sys.argv) > 1:
        observed = {}
        with open(sys.argv[1]) as log:
            for line in log:
                fields = line.split()
                assert fields[0::2] == ["Turn", "batch", "first", "second", "local", "reuse", "unverified"]
                turn, batch, n, _, _, _, failed = map(int, fields[1::2])
                assert not failed and (turn, batch) not in observed
                observed[turn, batch] = n
        assert observed == required
        print("All batches match.", sum(required.values()), "first entries.")

