"""Reproduce the two previous traps, a pinned pawn and the new normal opening."""
from pathlib import Path
import sys
import chess
import chess.pgn

if not __debug__:
    raise RuntimeError("Enable assertion checking")
here = Path(__file__).parent
roots = set((here / "roots.txt").read_text().splitlines())
games = []

def record(b, label):
    g = chess.pgn.Game.from_board(b)
    g.headers.update(Event=label, Date="2026.12.24", Round=str(len(games)+1))
    games.append(str(g))

def transfer(p, d, n):
    b = p if d else p.mirror()
    area = 0x7effff
    assert not b.turn and b.ep_square is None and not b.occupied_co[True] & ~area
    assert not b.occupied_co[False] & area
    layout = ''.join(b.piece_at(i).symbol() if b.occupied_co[True] >> i & 1 else '.'
                     for i in range(24))
    assert f"{n} {area:x} {layout}" in roots
    print(chess.COLOR_NAMES[d], "remaining", n, "certified", layout)

with (here / "../../ChessThreeCaptures/experiment/fourth.pgn").open() as source:
    for color, fix in [(True, "h2g3"), (False, "h7g6")]:
        original = chess.pgn.read_game(source)
        assert not original.errors and original.end().board().is_checkmate()
        b = chess.Board()
        for m in original.mainline_moves():
            assert b.is_legal(m) and not b.is_game_over(claim_draw=True)
            if b.is_capture(m):
                break
            b.push(m)
        assert b.turn == color and m.uci() == ("f2g3" if color else "f7g6")
        assert b.is_capture(chess.Move.from_uci(fix))
        b.push_uci(fix)
        transfer(b, color, 3)
        record(b, "Change the first capture in the old line")

for color, line in [(True, "Nc3 e5 d3 Nc6 Be3 Nf6 Qc1 d5 Nf3"),
                    (False, "e4 Nc6 d4 d6 Nf3 Be6 Nc3 Qc8 Bc4 Nf6")]:
    b = chess.Board()
    for san in line.split():
        move = b.parse_san(san)
        assert not b.is_capture(move)
        b.push(move)
    transfer(b, color, 4)
    record(b, "Uninterrupted five-move formation")

for first in ("e4", "e3"):
    b = chess.Board()
    for san in [first, "Nc6", "Bc4", "d6", "Qh5", "Be6", "Bxe6"]:
        b.push_san(san)
    assert b.is_pinned(chess.BLACK, chess.F7)
    assert not b.is_legal(chess.Move.from_uci("f7e6"))
    b.push_san("Qd7")
    b.push_san("Qxf7+")
    assert [m.uci() for m in b.legal_moves] == ["e8d8"]
    b.push_san("Kd8")
    record(b, "Pinned f-pawn in the black defence")

text = "\n\n".join(games)+"\n"
out = here / "examples.pgn"
if "--write" in sys.argv:
    out.write_text(text)
else:
    assert text == out.read_text()
print("Replayed", len(games), "examples, including both pinned pawn escapes.")
