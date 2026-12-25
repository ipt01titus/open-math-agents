"""Recount first Rxe6, early second landings and transfers in normal coordinates."""
import chess
from collections import Counter

board = chess.Board()
base = ("b8c6", "d7d6", "c8e6", "g8f6")
limits = {4:(2,84,690),5:(119,223,2194)}
counts = Counter()

def reply(uci):
    m = chess.Move.from_uci(uci)
    assert board.is_legal(m)
    board.push(m)

def after(t, j):
    if j == 6 - t:
        counts[t, "transfer"] += 1
        return
    for m in board.generate_legal_moves():
        if m.to_square >= 32:
            counts[t, "second"] += 1
            continue
        board.push(m)
        reply(("d8d7","g8f6")[j])
        after(t,j+1)
        board.pop()
        board.pop()

def walk(t):
    if t >= 4:
        for m in board.generate_legal_moves(from_mask=board.rooks,to_mask=chess.BB_E6):
            assert board.is_capture(m)
            counts[t, "first"] += 1
            board.push(m)
            reply("f7e6")
            after(t,0)
            board.pop()
            board.pop()
    if t < 5:
        for m in board.generate_legal_moves(to_mask=0xffffffff):
            board.push(m)
            reply(base[t-1])
            walk(t+1)
            board.pop()
            board.pop()

walk(1)
for t in limits:
    row = tuple(counts[t,k] for k in ("first","second","transfer"))
    assert row == limits[t]
    print(t, *row)
print("All three counts on each turn agree with the C++ log.")

# These three artificial examples use one of the recorded interior diagrams.
for row, expected in (("B7",["e8f7"]),("2B5",["e8d7"]),("B1B5",[])):
    p = chess.Board(f"4kb1r/1ppQp2p/p2p1p2/4p3/{row}/8/8/4K3 b - - 0 1")
    assert p.is_valid() and p.is_check()
    assert [m.uci() for m in p.legal_moves] == expected
    assert p.is_checkmate() == (not expected)
print("Synthetic diagrams with Ba4, Bc4 and both bishops passed.")

from pathlib import Path
import chess.pgn
with Path(__file__).with_name("boundary.pgn").open() as source:
    game = chess.pgn.read_game(source)
assert not game.errors
p = game.board()
landings = []
for i,m in enumerate(game.mainline_moves(),1):
    assert not p.is_game_over(claim_draw=True) and p.is_legal(m)
    if p.turn == chess.WHITE and m.to_square>=32:
        landings.append(m.uci())
    p.push(m)
    if i == 17:
        assert landings==["e3e6","h4h5","h5g6","g6g7","g7g8b"]
        bishops = int(p.pieces(chess.BISHOP,chess.WHITE)) & chess.BB_LIGHT_SQUARES
        assert bishops == chess.BB_C4 | chess.BB_F1
        print("Two light-squared bishops after 9.Bc4",p.fen())
assert i==20 and p.is_checkmate() and p.result()==game.headers["Result"]
print("Legal continuation to 10...Qg3# passed.")
