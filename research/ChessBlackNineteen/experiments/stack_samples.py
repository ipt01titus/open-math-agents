"""Reachable concrete fixtures in the residual late rook-stack branch.
Every history begins at the standard chess position, with the original
Nc6/d6/Be6/Nf6/Qd7 and Ra8-c8 policy until the first Rxb7.
Exploratory: absence of mate in these samples is not a proof.
"""
import chess,random,json,sys
from pathlib import Path
rng=random.Random(1906)
root=Path(__file__).resolve().parents[2]
# A legal preparation whose lower White distribution can be varied.
start='e2e3 b8c6 f1c4 d7d6 c4b3 c8e6 b3a4 g8f6 b1a3 d8d7 d2d3 a8c8 c1d2 c8a8 c2c4 a8c8 a1c1 c8a8 c1c3 a8c8 c3b3 c8a8 b3b4 a8c8 e3e4 c8a8 d3d4 a8c8 h2h4 c8a8 h1h3 a8c8 h3b3 c8a8'.split()
fixed={chess.B4,chess.B3,chess.B2,chess.A4}
low=0xffffffff
b0=chess.Board()
for u in start:
 m=chess.Move.from_uci(u);assert b0.is_legal(m);b0.push(m)
assert b0.turn and not b0.is_game_over(claim_draw=False)

def advance(b,m):
 m=chess.Move.from_uci(m) if isinstance(m,str) else m
 if not b.is_legal(m):return None
 c=b.copy();c.push(m)
 if c.is_game_over(claim_draw=False):return None
 return c

def quiet_walk():
 b=b0.copy()
 for _ in range(rng.randint(0,40)):
  ms=[m for m in b.legal_moves if m.to_square<32 and m.from_square not in fixed]
  rng.shuffle(ms)
  for m in ms:
   c=advance(b,m)
   if c is None:continue
   shuttle='a8c8' if c.piece_type_at(chess.A8)==chess.ROOK else 'c8a8'
   d=advance(c,shuttle)
   if d is not None:b=d;break
  else:break
 return b

def record(b,d,q,kind):
 key=(b.board_fen(),b.turn,b.castling_rights,b.ep_square,d,q)
 if key not in seen:
  seen.add(key);i=len(results);results.append(dict(id=i,fen=b.fen(),history=[m.uci() for m in b.move_stack],d=d,q=q,kind=kind))

def attacks(b):
 c=advance(b,'b4b7')
 if c is None:return
 rb='a8b8' if c.piece_type_at(chess.A8)==chess.ROOK else 'c8b8'
 c=advance(c,rb)
 if c is None:return
 c=advance(c,'b7b8')
 if c is None:return
 # The king is checked; this is the direct residual after 2 captures.
 c=advance(c,'d7c8')
 if c is None:return
 for m in c.legal_moves:
  if m.to_square==chess.C8 and m.from_square==chess.B8:
   q=advance(c,m)
   if q is not None:record(q,3,1,'Rxc8')
  if m.to_square!=chess.C6 or c.piece_type_at(m.from_square) not in (chess.BISHOP,chess.QUEEN):continue
  q=advance(c,m)
  if q is None:continue
  k=chess.piece_symbol(c.piece_type_at(m.from_square)).upper()+'xc6'
  record(q,3,1,k)
  r=advance(q,'e8d8')
  if r is None:continue
  for n in r.legal_moves:
   if (n.to_square in (chess.A5,chess.C5) and r.piece_type_at(n.from_square)==chess.KNIGHT) or (n.to_square==chess.C7 and r.piece_type_at(n.from_square)==chess.QUEEN):
    z=advance(r,n)
    if z is not None:record(z,2,1-int(r.is_capture(n)),k+'+'+n.uci())

def packed(row):
 b=chess.Board(row['fen']);mirror=lambda v:sum(1<<(s^56) for s in chess.scan_forward(v))
 rights=(1 if b.has_queenside_castling_rights(False) else 0)|(2 if b.has_kingside_castling_rights(False) else 0)|(4 if b.has_queenside_castling_rights(True) else 0)|(8 if b.has_kingside_castling_rights(True) else 0)
 nums=[mirror(b.occupied_co[c]) for c in (False,True)]+[mirror(b.pieces_mask(k,False)|b.pieces_mask(k,True)) for k in chess.PIECE_TYPES]
 return ' '.join(map(str,[row['id'],int(b.turn),row['d'],row['q'],*nums,-1 if b.ep_square is None else b.ep_square^56,rights]))
if __name__=='__main__':
 seen=set();results=[]
 p=Path(sys.argv[1]);p.mkdir(exist_ok=True,parents=True)
 for i in range(int(sys.argv[2])):attacks(quiet_walk())
 # Prioritize the two-landings-left diagnostic nodes.
 results.sort(key=lambda r:r['d'])
 (p/'samples.json').write_text(json.dumps(results,indent=1)+'\n')
 print(len(results),'unique reachable diagnostic positions')
 for subset in (2,3):
  rows=[r for r in results if r['d']==subset]
  (p/f'mates{ subset }.txt').write_text('\n'.join(map(packed,rows))+'\n')
  print(subset,len(rows))
