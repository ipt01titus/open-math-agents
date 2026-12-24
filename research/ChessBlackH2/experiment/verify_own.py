"""Recheck both pairs of examples using chess 1.11.2."""
from pathlib import Path
import chess
import chess.pgn


def verify(filename: str, forced: bool) -> None:
    with Path(__file__).with_name(filename).open(encoding="utf-8") as source:
        for defender in (chess.BLACK, chess.WHITE):
            game = chess.pgn.read_game(source)
            assert game is not None and not game.errors
            board = chess.Board()
            count = 0
            moves = list(game.mainline_moves())
            for i, move in enumerate(moves):
                assert board.outcome(claim_draw=True) is None
                assert move in board.legal_moves
                if i == len(moves) - 2:
                    assert board.turn == defender and count == 13
                    assert board.is_capture(move)
                    if forced:
                        assert board.is_check() and list(board.legal_moves) == [move]
                        pos = board if defender == chess.BLACK else board.mirror()
                        assert pos.fen().split()[:4] == [
                            "rnb2rQk/1p2b1pp/p2p3N/5p2/8/2pK4/8/8", "b", "-", "-"
                        ]
                if i == len(moves) - 1:
                    assert count == 14 and board.turn != defender
                    assert chess.popcount(board.occupied_co[board.turn]) == 2
                    assert board.piece_type_at(move.from_square) == (
                        chess.KNIGHT if forced else chess.QUEEN
                    )
                count += int(board.turn == defender and board.is_capture(move))
                board.push(move)
            assert count == 14 and board.is_checkmate() and board.turn == defender
            assert game.headers["Result"] == board.result()
            print(filename, chess.COLOR_NAMES[defender], len(moves), board.result())
        assert chess.pgn.read_game(source) is None


if __name__ == "__main__":
    verify("OwnCaptureExamples.pgn", False)
    verify("ForcedRecapture.pgn", True)
