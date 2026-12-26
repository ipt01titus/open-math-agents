"""Generate reachable stacks with Qe4->Qa8 or Qc4->Qxc7.
These are the first two uncovered event/source combinations when
the queen observation at the original Nd8 node is entirely removed."""
import importlib.util
import chess,random,json,sys
from pathlib import Path
p=Path(__file__).resolve().parents[2]/'ChessBlackTwenty/experiments/nd8_samples.py'
spec=importlib.util.spec_from_file_location('seeds',p)
a=importlib.util.module_from_spec(spec);spec.loader.exec_module(a)
rng=random.Random(20261227)
out=Path(sys.argv[1]);out.mkdir(parents=True,exist_ok=True)
target_count=int(sys.argv[2])
base_history=[m.uci() for m in a.b0.move_stack]
# Keep e3 occupied, use castling plus the c-file for the second
# rook; for c4, use the d-file instead of pushing the c-pawn.
def prepared(prefix,white,first):
 h=base_history[:prefix]
 black=[first,'a8c8' if first=='c8a8' else 'c8a8']
 for j,u in enumerate(white.split()):h.extend([u,black[j%2]])
 b=chess.Board()
 for u in h:
  assert b.is_legal(chess.Move.from_uci(u)),u
  b.push_uci(u)
 return b
seeds={
 chess.E4:prepared(24,'g1f3 d1e2 e1g1 f1c1 c1c3 c3b3 f3h4 e2f3 f3e4','c8a8'),
 chess.C4:prepared(10,'d2d4 e3e4 c1f4 d1e2 a1d1 d1d3 d3b3 b3b4 h2h4 h1h3 h3b3 e2c4','a8c8')
}
for q,destination in [(chess.E4,chess.A8),(chess.C4,chess.C7)]:
 count=0
 for repeat in range(5000):
  if count>=target_count:break
  b=seeds[q].copy()
  for i in range(rng.randint(10,55)):
   # Once reached, retain the exact queen square.
   place=b.queen(chess.WHITE) if hasattr(b,'queen') else next(iter(b.pieces(chess.QUEEN,chess.WHITE)),None)
   ms=[m for m in b.legal_moves if m.to_square<32 and m.from_square not in a.fixed and (place!=q or m.from_square!=place)]
   rng.shuffle(ms);ms.sort(key=lambda m:m.from_square==place and m.to_square==q,reverse=True)
   for m in ms:
    c=a.advance(b,m)
    if c is None:continue
    z=a.shuttle(c)
    if z is not None:b=z;break
   else:break
  if b.piece_at(q)!=chess.Piece(chess.QUEEN,chess.WHITE):continue
  for u in ['b4b7','a8b8' if b.piece_type_at(chess.A8)==chess.ROOK else 'c8b8','b7b8','c6d8']:
   b=a.advance(b,u)
   if b is None:break
  if b is None:continue
  m=chess.Move(q,destination);cap=b.is_capture(m)
  c=a.advance(b,m)
  if c is None:continue
  before=len(a.rows);a.record(c,3,2-int(cap),m.uci());count+=len(a.rows)-before
 print(chess.square_name(q),'->',chess.square_name(destination),count,'unique reachable samples',flush=True)
(out/'samples.json').write_text(json.dumps(a.rows,separators=(',',':'))+'\n')
(out/'input.txt').write_text('\n'.join(map(a.packed,a.rows))+'\n')
