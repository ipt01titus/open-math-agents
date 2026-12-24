"""Audit first landings independently in standard White coordinates."""
from collections import Counter
import chess

REPLIES = ["b8c6", "d7d6", "c8e6", "g8f6"]
ZONE = chess.BB_ALL ^ 0xffffffff


def counts():
    board = chess.Board()
    memo = {}

    def visit(depth):
        # Identical legal moves at equal boards with the same rights and ep.
        # These histories are too short for an automatic repetition or clock draw.
        key = depth, board._transposition_key()
        if key in memo:
            return memo[key]
        results = Counter()
        results[depth, "prefix"] = 1
        for move in board.generate_legal_moves(to_mask=ZONE):
            results[depth, "total"] += 1
            results[depth, board.piece_type_at(move.from_square)] += 1
        if depth < len(REPLIES):
            response = chess.Move.from_uci(REPLIES[depth])
            for move in board.generate_legal_moves(to_mask=0xffffffff):
                board.push(move)
                assert board.is_legal(response)
                board.push(response)
                results.update(visit(depth + 1))
                board.pop()
                board.pop()
        memo[key] = results
        return results

    return visit(0)


if __name__ == "__main__":
    result = counts()
    assert result[0, "total"] == 0
    assert [result[1, k] for k in chess.PIECE_TYPES] == [8, 6, 8, 0, 2, 0]
    print("White turn, prefixes, first landings, P N B R Q K")
    for d in range(1, 5):
        row = [result[d, i] for i in chess.PIECE_TYPES]
        assert sum(row) == result[d, "total"]
        print(d+1, result[d, "prefix"], result[d, "total"], *row, flush=True)
