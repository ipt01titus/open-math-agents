"""Audit the new b5 first-landing transfer without restricting the intruder kind."""
from pathlib import Path
import importlib.util
import chess
root=Path(__file__).resolve().parent
spec=importlib.util.spec_from_file_location('twelve',root.parent/'ChessBlackTwelve/audit.py')
a=importlib.util.module_from_spec(spec);spec.loader.exec_module(a)
def verify(log,t=25,rook=1):
 forgot=a.sq(t)
 a8,c8=a.setup(0),a.setup(1)
 # Exactly six geometrically possible types, in each original phase.
 types={k for u,k in a.entries(a8) if u==t}
 for b in (a8,c8):
  assert {k for u,k in a.entries(b) if u==t}==types
  assert b.piece_at(forgot) is None
 # a8 is already a phase of the previous alternative B strategy.
 prior=a.load(f'B{t}.log')
 assert prior==[[str(t),'-2',str(p),'-1','5/4','PASS'] for p in (0,1)]
 # New transfer from the C8 phase, with the b5 intruder outside the retained core.
 a.safe_reply(c8,'c8'+a.square(rook),forgot)
 b=c8.copy(stack=False)
 retained=a.UP^(1<<forgot);ext=chess.BB_ALL^retained
 required=set()
 for s in chess.scan_forward(ext):
  assert b.piece_at(s) is None
  for k in chess.PIECE_TYPES:
   if k==chess.PAWN and s<8:continue
   b.set_piece_at(s,chess.Piece(k,chess.WHITE))
   for m in b.generate_pseudo_legal_moves(from_mask=1<<s,to_mask=retained):
    dest=m.to_square
    if b.piece_type_at(dest)==chess.KING:continue
    if k==chess.KING and b.is_attacked_by(chess.BLACK,dest):continue
    assert not m.promotion
    required.add((dest^56,k-1,4,4-int(b.is_capture(m))))
   b.remove_piece_at(s)
 data=[l.split() for l in Path(log).read_text().splitlines()]
 assert data[0]==(['swap','25','1','budget','5','4'] if t==25 else ['transfer','24','0','1','budget','5','4'])
 listed=set();gaps=set()
 for row in data:
  if row[0]!='next':continue
  assert row[1:3]==['2','-1'] and row[-1]=='0' and row[-2] in ('PASS','OPEN')
  event=tuple(map(int,row[3:7]))
  assert event not in listed;listed.add(event)
  if row[-2]=='OPEN':gaps.add(event)
 assert required<=listed,(required-listed,listed-required)
 assert len(listed)==(82 if t==25 else 83)
 assert gaps==(set() if t==25 else {(20,3,4,3)})
 assert data[-2]==['wait','REF','g7g6']
 assert data[-1][:5]==['phase',str(len(listed)),str(len(gaps)),'cuts','0']
 a.safe_reply(c8,'g7g6',forgot)
 b=a.setup(rook,1);a.safe_reply(b,'g7g6',forgot)
 assert b.board_fen()==c8.board_fen()
 # All true uncharged moves (including later ignored b5 landings) can
 # use the old proof with a bigger remaining budget: 5/4.
 covered=types.copy()
 if t==24:
  # Only Rxe6 is open and the R cannot have come from a5.
  b=chess.Board(None);b.set_piece_at(forgot,chess.Piece(chess.ROOK,True))
  assert not list(b.generate_pseudo_legal_moves(from_mask=1<<forgot,to_mask=chess.BB_E6))
  covered=set()
  for k in sorted(types):
   p=Path(log).with_name(f'QuietA24Type{k}.log')
   if not p.exists() or not p.read_text().strip():continue
   l=p.read_text().split();assert l[:7]==['retained','24',str(k),'20','3','4','3']
   if l[7]=='PASS':covered.add(k)
  assert 4 in types # previously proved Q-a5 under the original A cycle.
 print(a.square(t),'required',len(required),'listed',len(listed),'both phases; types',sorted(types),'new transfer covers',sorted(covered),'handoff verified')
 return covered
if __name__=='__main__':
 import sys
 p=Path(sys.argv[1]) if len(sys.argv)>1 else root/'logs'
 verify(p/'QuietSwap25.log')
 if (p/'QuietA24.log').exists():verify(p/'QuietA24.log',24,0)
