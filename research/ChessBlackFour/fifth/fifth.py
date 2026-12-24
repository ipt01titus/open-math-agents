"""Reconcile both PGN games with the Lean move lists and the old and new tables."""
from pathlib import Path
import re
import sys
import chess
import chess.pgn

if not __debug__:
    raise RuntimeError("Run without -O")
here = Path(__file__).resolve().parent
base = Path(sys.argv[1]) if len(sys.argv) > 1 else here / "../../ChessFourCaptures/experiment"


def table(file):
    rows = {}
    for line in file.read_text().splitlines():
        depth, zone, board, *actions = line.split()
        assert len(actions) == 25
        rows[int(depth), int(zone,16), board] = actions
    return rows


old = table(base / "local.txt")
new = table(here / "fifth.txt")
lean = (here / "FifthBase.lean").read_text().split("def moves :")[1].split("def finish")[0]
area = 0x7effff


def layout(p, mask=area):
    assert not p.turn and not p.has_legal_en_passant()
    assert not (p.occupied_co[chess.BLACK] & mask)
    assert not (p.occupied_co[chess.WHITE] & ~mask)
    return "".join(p.piece_at(i).symbol() if p.occupied_co[chess.WHITE] >> i & 1 else "."
                   for i in range(24))


def check(game, defender):
    assert game and not game.errors
    color = "white" if defender else "black"
    source = lean.split("| ." + color + " =>")[1].split("| .")[0]
    moves = [chess.Move(chess.square(int(a),int(b)), chess.square(int(c),int(d)))
             for a,b,c,d in re.findall(r"mv (\d) (\d) (\d) (\d)",source)]
    assert moves == list(game.mainline_moves())
    setup = "b1c3 d2d3 c1e3 d1c1 g1f3".split()
    captures = []
    p = game.board()
    assert p.fen() == chess.Board().fen()
    answer = None
    for ply,move in enumerate(moves,1):
        assert p.is_legal(move) and not p.is_game_over(claim_draw=True)
        q = p if defender else p.mirror()
        m = move if defender else chess.Move(chess.square_mirror(move.from_square),
                                              chess.square_mirror(move.to_square))
        assert q.is_legal(m)
        if q.turn:
            expected = setup.pop(0) if setup else answer
            assert m.uci() == expected
            if len(captures) == 3:
                assert expected == "f2g3"
                alt = chess.Move.from_uci("h2g3")
                assert q.is_legal(alt) and q.is_capture(alt)
                changed = q.copy(stack=False)
                changed.push(alt)
                assert (2,0x7eff7f,layout(changed,0x7eff7f)) in old
        elif setup:
            assert not q.is_capture(m) and not (area >> m.to_square & 1)
        elif len(captures) < 4:
            board = layout(q)
            index = 1 + m.to_square if area >> m.to_square & 1 else 0
            answer = old[4-len(captures),area,board][index]
            if len(captures) == 3:
                assert new[2,area,board][index] == "h2g3"
        if p.is_capture(move):
            captures.append(ply)
        p.push(move)
    assert captures == [len(moves)-j for j in (6,5,3,1,0)]
    assert p.is_checkmate() and p.turn == defender and p.result() == game.headers["Result"]
    print(color, len(moves), captures, p.fen())


with (here / "fifth.pgn").open() as source:
    for color in [chess.WHITE, chess.BLACK]:
        check(chess.pgn.read_game(source), color)
    assert chess.pgn.read_game(source) is None
