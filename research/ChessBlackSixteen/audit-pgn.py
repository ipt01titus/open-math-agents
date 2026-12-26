"""Verify the two legal counterexamples to fixed (not optimal) defenses."""
from pathlib import Path
import chess,chess.pgn
root=Path(__file__).resolve().parent
for i,expected in [(1,(45,5,4)),(2,(43,4,4))]:
 with (root/'experiments'/f'b7-qxc6-mate-{i}.pgn').open() as f:g=chess.pgn.read_game(f)
 assert not g.errors
 b=g.board();n=land=cap=0
 for m in g.mainline_moves():
  assert b.is_legal(m)
  if b.turn and m.to_square>=32:land+=1;cap+=b.is_capture(m)
  b.push(m);n+=1
 assert b.is_checkmate() and not b.turn
 print(i,n,land,cap,'checkmate after legal play')
 assert (n,land,cap)==expected,(n,land,cap,expected)
