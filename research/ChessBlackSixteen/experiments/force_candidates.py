import chess,chess.pgn,random,json
from pathlib import Path
rng=random.Random(92625)
with open('ChessBlackFourteen/experiments/b7-double-rook-mate.pgn') as f:g=chess.pgn.read_game(f)
b=g.board()
for i,m in enumerate(g.mainline_moves()):
 if i==34: break
 b.push(m)
assert b.turn==chess.WHITE and b.piece_at(chess.A4)==chess.Piece(chess.BISHOP,True)
fixed={chess.A4,chess.B3,chess.B4,chess.B2}
def after(a):
 a=a.copy(stack=True)
 try:
  a.push_san('Rxb7')
  a.push_san('Rb8')
  a.push_san('Rxb8+')
 except: return
 assert a.turn==chess.BLACK and a.is_check()
 return a
def step(a):
 opts=[m for m in a.legal_moves if m.to_square<32 and m.from_square not in fixed]
 if not opts:return
 # favour mobilizing the second knight and queen and the dark bishop
 weights=[6 if a.piece_type_at(m.from_square) in (chess.KNIGHT,chess.QUEEN,chess.BISHOP) else 1 for m in opts]
 m=rng.choices(opts,weights)[0];a.push(m)
 m=chess.Move.from_uci('a8c8' if a.piece_at(chess.A8) else 'c8a8')
 if not a.is_legal(m):return
 a.push(m)
 return a
def mirror(mask):
 return sum(1<<(s^56) for s in chess.scan_forward(mask))
seen=set();n=0
with open('ChessBlackSixteen/experiments/force_candidates.jsonl','w') as js,open('ChessBlackSixteen/experiments/force_candidates.txt','w') as raw:
 for j in range(1600):
  a=b.copy(stack=True)
  for _ in range(j%9):
   a=step(a)
   if a is None:break
  if a is None:continue
  p=after(a)
  if p is None:continue
  k=p.board_fen()+str(p.castling_rights)
  if k in seen:continue
  seen.add(k)
  rights=(1 if p.has_queenside_castling_rights(chess.BLACK) else 0)|(2 if p.has_kingside_castling_rights(chess.BLACK) else 0)|(4 if p.has_queenside_castling_rights(chess.WHITE) else 0)|(8 if p.has_kingside_castling_rights(chess.WHITE) else 0)
  nums=[mirror(p.occupied_co[c]) for c in (chess.BLACK,chess.WHITE)]+[mirror(p.pieces_mask(k,False)|p.pieces_mask(k,True)) for k in chess.PIECE_TYPES]
  print(n,*nums, -1 if p.ep_square is None else p.ep_square^56,rights,file=raw)
  print(json.dumps({'id':n,'fen':p.fen(),'history':[m.uci() for m in p.move_stack]}),file=js)
  n+=1
print(n,'distinct reachable roots')
