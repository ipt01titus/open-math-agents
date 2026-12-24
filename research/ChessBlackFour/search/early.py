"""Recount first-landing prefixes independently in ordinary coordinates."""
import collections
import pathlib

import chess

REPLIES = [chess.Move.from_uci(u) for u in
           ("b8c6", "d7d6", "c8e6", "d8d7", "g8f6")]
ZONE = chess.BB_ALL ^ 0xffffffff


def counts():
    board = chess.Board()
    memo = {}

    def visit(depth):
        # Same board, castling rights, side to move and en passant give
        # identical successors. No automatic draw is near in six moves.
        key = depth, board._transposition_key()
        if key in memo:
            return memo[key]
        by_turn = collections.Counter()
        by_turn[depth, "prefix"] = 1
        if depth == len(REPLIES):
            by_turn[depth, "land"] = sum(
                1 for _ in board.generate_legal_moves(to_mask=ZONE))
        else:
            for move in board.legal_moves:
                if move.to_square >= 32:
                    by_turn[depth, "land"] += 1
                    continue
                board.push(move)
                response = REPLIES[depth]
                assert board.is_legal(response)
                board.push(response)
                by_turn.update(visit(depth + 1))
                board.pop()
                board.pop()
        memo[key] = by_turn
        return by_turn

    return visit(0)


if __name__ == "__main__":
    result = counts()
    assert result[0, "land"] == 0
    recorded = pathlib.Path(__file__).with_suffix(".log").read_text()
    for stage in range(1, 6):
        lines = (f"First landing on White turn {stage+1}\n"
                 f"Outside prefixes {result[stage, 'prefix']}\n"
                 f"First landings {result[stage, 'land']}\n")
        print(lines, end="", flush=True)
        assert lines in recorded
    assert recorded.count("Unverified 0\n") == 5
