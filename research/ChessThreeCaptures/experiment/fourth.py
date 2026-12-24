"""Check both fourth-capture traps against the policy, including possible draws."""
from pathlib import Path
import json
import chess as C
import chess.pgn

if not __debug__:
    raise RuntimeError("Enable assertion checking")

HERE = Path(__file__).parent
POLICY = json.loads((HERE / "cert.json").read_text())
MAIN = ("b1c3", "d2d3", "d1d2", "e2e3", "g1f3")
LOCAL = 0x7effff


def check(game, defender):
    p = game.board()
    assert p.fen() == C.Board().fen() and not game.errors
    remaining = 3
    stage = 0
    count = 0
    last = None
    for move in game.mainline_moves():
        assert not p.is_game_over(claim_draw=True) and p.is_legal(move)
        view = p if defender == C.WHITE else p.mirror()
        m = move if defender == C.WHITE else C.Move(C.square_mirror(move.from_square),
                                                   C.square_mirror(move.to_square))
        assert not move.promotion and view.is_legal(m)
        if p.turn == defender:
            if stage < len(MAIN):
                assert m.uci() == MAIN[stage]
                if stage == 2:
                    assert len(view.attackers(C.BLACK, C.F2)) < 2
                stage += 1
            else:
                assert remaining > 0 and m.uci() == expected
        elif stage < len(MAIN):
            assert not C.BB_SQUARES[m.to_square] & LOCAL and not p.is_capture(move)
        elif remaining > 0:
            assert not view.occupied_co[C.WHITE] & ~LOCAL
            assert not view.occupied_co[C.BLACK] & LOCAL
            key = str(remaining) + ''.join(view.piece_at(i).symbol() if view.occupied_co[C.WHITE]
                                         & (1 << i) else '.' for i in range(24))
            rule = POLICY[key]
            if C.BB_SQUARES[m.to_square] & LOCAL:
                expected = rule['replies'][C.square_name(m.to_square)]
            else:
                expected = rule['quiet']
        else:
            assert count == last + 1 and p.is_capture(move)
        remaining -= int(p.is_capture(move))
        if remaining == 0:
            assert p.turn == defender and p.is_capture(move)
            last = count
            # At the critical choice, two off-region captures also take
            # the queen and avoid every immediate mate in one.
            for text in ("e3f4","g3f4"):
                alt = C.Move.from_uci(text)
                assert view.is_legal(alt) and view.piece_type_at(C.F4)==C.QUEEN
                q = view.copy(stack=False)
                q.push(alt)
                replies = 0
                for candidate in q.legal_moves:
                    q.push(candidate)
                    assert not q.is_checkmate()
                    replies += 1
                    q.pop()
                print(C.COLOR_NAMES[defender],text,"in relative coordinates,",replies,"replies, no mate in one")
        p.push(move)
        count += 1
    assert remaining == -1 and p.turn == defender and p.is_checkmate()
    assert game.headers["Result"] == p.result()
    print(C.COLOR_NAMES[defender], count, "plies. Mate on capture four.")


if __name__ == "__main__":
    with (HERE / "fourth.pgn").open() as source:
        check(chess.pgn.read_game(source), C.WHITE)
        check(chess.pgn.read_game(source), C.BLACK)
        assert chess.pgn.read_game(source) is None
