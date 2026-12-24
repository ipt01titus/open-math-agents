"""Replay the fifth-landing example and its repair with python-chess."""
from pathlib import Path

import chess
import chess.pgn


def replay(game):
    board = game.board()
    landings = []
    node = game
    repair = None
    while node.variations:
        assert not board.is_game_over()
        if len(node.variations) > 1:
            assert len(node.variations) == 2 and repair is None
            assert len(landings) == 2 and board.fullmove_number == 8
            assert board.turn == chess.BLACK
            alt = node.variations[1].move
            assert alt in board.legal_moves and alt.uci() == "c7b6"
            assert board.san(alt) == "cxb6"
            repair = board.copy()
            repair.push(alt)
        node = node.variations[0]
        move = node.move
        assert move in board.legal_moves
        if board.turn == chess.WHITE and chess.square_rank(move.to_square) >= 4:
            landings.append((board.fullmove_number, board.san(move)))
        board.push(move)
        assert board.is_valid()
    assert board.is_checkmate() and board.turn == chess.BLACK
    assert board.result() == game.headers["Result"] == "1-0"
    assert landings == [(4, "Bb5"), (8, "Qb6"), (10, "Qxb7"),
                        (11, "Qxb8+"), (12, "Rxb8#")]
    assert repair and repair.is_valid() and repair.turn == chess.WHITE
    assert all(chess.square_rank(s) < 4 for s, p in repair.piece_map().items()
               if p.color == chess.WHITE)
    assert repair.board_fen().split("/")[:4] == [
        "r3kb1r", "pp1qpppp", "1pnpbn2", "8"]
    print("White landings", " ".join(f"{n}.{m}" for n, m in landings))
    print("After 8...cxb6", repair.fen())


if __name__ == "__main__":
    with Path(__file__).with_name("trap.pgn").open(encoding="utf-8") as source:
        game = chess.pgn.read_game(source)
        assert game and not game.errors
        replay(game)
