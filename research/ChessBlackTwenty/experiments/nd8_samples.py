"""Generate reproducible legal preparations of the b7 rook stack.

The initial black shell and shuttle are fixed up to Rxb7 Rb8 Rxb8+ Nd8.
A random legal walk varies other White lower-half pieces; the queen stays
at h3 or g4 (both squares explicitly covered in the earlier abstraction).
Each record includes a full history so it can be checked independently.
"""
import chess,random,json,sys
from pathlib import Path
rng=random.Random(20261226)
here=Path(__file__).resolve().parents[2]
src=json.loads((here/'ChessBlackNineteen/logs/ShortMate.json').read_text())
seed=src['history'][:-5]
b0=chess.Board()
for u in seed:b0.push_uci(u)
assert b0.turn and b0.piece_at(chess.H3)==chess.Piece(chess.QUEEN,chess.WHITE)
fixed={chess.B4,chess.B3,chess.B2,chess.A4}
seen=set();rows=[]

def advance(b,u):
 m=chess.Move.from_uci(u) if isinstance(u,str) else u
 if not b.is_legal(m):return None
 z=b.copy();z.push(m)
 if z.is_game_over(claim_draw=False) or not z.turn and z.can_claim_draw():return None
 return z

def shuttle(c):
 return advance(c,'a8c8' if c.piece_type_at(chess.A8)==chess.ROOK else 'c8a8')

def walk():
 b=b0.copy()
 if rng.randrange(2):
  z=advance(b,'h3g4')
  if z is not None:b=shuttle(z) or b
 for _ in range(rng.randint(0,40)):
  ms=list(b.legal_moves);rng.shuffle(ms)
  for m in ms:
   if m.to_square>=32 or m.from_square in fixed or b.piece_type_at(m.from_square)==chess.QUEEN:continue
   z=advance(b,m)
   if z is None:continue
   c=shuttle(z)
   if c is not None:b=c;break
  else:break
 return b

def record(b,d,q,event):
 key=(b.board_fen(),b.turn,b.castling_rights,b.ep_square,d,q)
 if key in seen:return
 seen.add(key)
 rows.append(dict(id=len(rows),fen=b.fen(),history=[m.uci() for m in b.move_stack],d=d,q=q,event=event))

def attacks(b):
 c=advance(b,'b4b7')
 if c is None:return
 c=advance(c,'a8b8' if c.piece_type_at(chess.A8)==chess.ROOK else 'c8b8')
 if c is None:return
 c=advance(c,'b7b8')
 if c is None:return
 c=advance(c,'c6d8')
 if c is None:return
 record(c,4,2,'Nd8')
 for m in list(c.legal_moves):
  if (m.to_square==chess.D5 and c.piece_type_at(m.from_square)==chess.KNIGHT
      or m.to_square==chess.A5 and c.piece_type_at(m.from_square)==chess.BISHOP):
   z=advance(c,m)
   if z is not None:record(z,3,2-int(c.is_capture(m)),m.uci())

def packed(row):
 b=chess.Board(row['fen']);mirror=lambda v:sum(1<<(s^56) for s in chess.scan_forward(v))
 rights=(1 if b.has_queenside_castling_rights(False) else 0)|(2 if b.has_kingside_castling_rights(False) else 0)|(4 if b.has_queenside_castling_rights(True) else 0)|(8 if b.has_kingside_castling_rights(True) else 0)
 nums=[mirror(b.occupied_co[c]) for c in (False,True)]+[mirror(b.pieces_mask(k,False)|b.pieces_mask(k,True)) for k in chess.PIECE_TYPES]
 return ' '.join(map(str,[row['id'],int(b.turn),row['d'],row['q'],*nums,-1 if b.ep_square is None else b.ep_square^56,rights]))

if __name__=='__main__':
 p=Path(sys.argv[1]);p.mkdir(exist_ok=True,parents=True)
 for i in range(int(sys.argv[2])):attacks(walk())
 (p/'samples.json').write_text(json.dumps(rows,indent=1)+'\n')
 print(len(rows),'unique reachable positions',flush=True)
 for d in (3,4):
  chosen=[r for r in rows if r['d']==d]
  (p/f'mates{d}.txt').write_text('\n'.join(map(packed,chosen))+'\n')
  print(d,len(chosen),flush=True)
