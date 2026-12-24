"""Replay PGN, count the four landings, test mate in one, export moves."""
import chess
import chess.pgn
import sys
from pathlib import Path

with Path(__file__).with_name("e6.pgn").open() as source, open(sys.argv[1], "w") as out:
    for label, sequence in [
            ("a8R", "Re6 Ne6 Qe6 Qe6"),
            ("c8R", "Re6 Ne6 Qe6 Bf6"),
            ("c8N", "Ne6 Ne6 Qe6 Bf6")]:
        game = chess.pgn.read_game(source)
        assert not game.errors
        p = chess.Board()
        arrivals = []
        uci = []
        for m in game.mainline_moves():
            assert p.outcome() is None and p.is_legal(m)
            if p.turn and m.to_square >= 32:
                if not arrivals:
                    assert p.piece_at(chess.parse_square(label[:2])) == chess.Piece(chess.ROOK, False)
                assert p.is_capture(m)
                arrivals.append(p.piece_at(m.from_square).symbol() + chess.square_name(m.to_square))
            uci.append(m.uci())
            p.push(m)
        assert not p.turn and p.outcome() is None
        assert " ".join(arrivals) == sequence
        print(label, *uci, file=out)
        pairs = 0
        for r in list(p.legal_moves):
            p.push(r)
            for w in list(p.legal_moves):
                p.push(w)
                assert not p.is_checkmate()
                p.pop()
                pairs += 1
            p.pop()
        print(label, sequence, p.legal_moves.count(), "replies,", pairs, "reply pairs, no immediate mate")
    assert chess.pgn.read_game(source) is None
