"""Audit exact geometry and new subcertificates of the last late Rxb7 class.

The starting branch has an actual b2 pawn, b3 heavy and a4 pin.  Qc8
is followed by exactly one unchanged-core white move and ...Kd8.
All test results apply only to this conditional branch.
"""
from pathlib import Path
import chess
from audit_early import audit,a,P,N,B,R,Q,K
root=Path(__file__).resolve().parent
def rows(p):return [l.split() for l in p.read_text().splitlines() if l.strip()]
def phase(s,p,gaps):
 found={}
 data=rows(p)
 for l in data:
  if l[0]!='next':continue
  key=tuple(map(int,l[1:5]));assert key not in found
  found[key]=(tuple(map(int,l[5:7])),l[7])
 assert all(found[k][0]==v for k,v in s.events().items())
 assert {k for k,v in found.items() if v[1]=='OPEN'}==set(gaps)
 assert data[-1][:5]==['phase',str(len(found)),str(len(gaps)),'cuts','0']
 print(p.name,'events',len(found),'gaps',len(gaps))
def verify(logs=root/'logs'):
 s=a.root_b7(R).after_white(*a.inside(0,1,R)).after_black(11,2).after_black(4,3)
 gaps=[a.inside(0,2,R),a.ent(18,Q),a.ent(24,B)]
 phase(s,logs/'Qc8-wait-Kd8.log',gaps)
 x=s.after_white(*gaps[0])
 y=x.after_black(3,2);z=x.after_black(20,2)
 phase(y,logs/'Qc8-Kd8-Rxc8-Kxc8.log',[a.ent(18,N)])
 phase(z,logs/'Qc8-Kd8-Rxc8-Bxc8.log',[a.ent(2,Q)])
 assert audit.sources(y,18,N)=={33,35}
 assert audit.sources(z,2,Q)=={38,47}
 # In the original stack, b3 is WHITE and b2 is the white pawn.
 # A white bishop on a4 cannot leave it with a lower destination.
 # Verify the full lower ray geometry for that blocked bishop,
 # the blocked pawn, and the heavy whose lower destinations matter.
 b=chess.Board(None);b.turn=True
 for pc in (chess.ROOK,chess.QUEEN):
  b.set_piece_at(chess.B2,chess.Piece(chess.PAWN,True))
  b.set_piece_at(chess.B3,chess.Piece(pc,True))
  b.set_piece_at(chess.A4,chess.Piece(chess.BISHOP,True))
  for src in (chess.A4,chess.B2):
   assert not list(b.generate_pseudo_legal_moves(from_mask=1<<src,to_mask=0xffffffff))
  if pc==chess.ROOK:
   assert {m.to_square^56 for m in b.generate_pseudo_legal_moves(from_mask=1<<chess.B3,to_mask=0xffffffff)}=={33,40,42,43,44,45,46,47}
 # If initial a4 pin is Q it cannot be one of the double threats:
 # Qg4 is blocked by Nd4 and Qh3 is not a ray. Nb4 must have moved
 # on the only wait (b4 was vacated by the first rook), so cannot
 # be simultaneous with a queen relocation from a4.
 b=chess.Board(None);b.turn=True
 b.set_piece_at(chess.A4,chess.Piece(chess.QUEEN,True))
 b.set_piece_at(chess.D4,chess.Piece(chess.KNIGHT,True))
 assert not list(b.generate_pseudo_legal_moves(from_mask=1<<chess.A4,to_mask=chess.BB_G4|chess.BB_H3))
 # If both threats and Nb4, the knight moved on the only wait.
 # The bishop a4 and a rook b3 must therefore still be present:
 # Q cannot have been the b3 heavy or a4 pin because Q is g4/h3.
 # If Nd4, only the bishop on a4 and the b2 pawn are required.
 for ns in (33,35):
  for qs in (38,47):
   extra=3 if ns==33 else 1
   known=[(49,P),(ns,N),(qs,Q),(32,B)]
   if extra==3:known.append((41,R))
   r=rows(logs/f'KingKnown-{ns}-{qs}-{extra}.log')
   assert len(r)==1 and r[0][:7]==['double',str(ns),str(qs),str(extra),'3','1','PASS']
   f,t=map(int,r[0][7:9]);assert (f,t)==(3,2)
   audit.safe_observed(x,known,f,t)
 print('Rxc8 after the Qc8 wait: both single-threat exclusions and all four simultaneous source cases certified')
 # Check additional observed positive cases; never claim absent or OPEN cases.
 tested=passed=0
 for p in sorted(logs.glob('KingWait-*.log')):
  data=rows(p)
  if not data:continue
  assert len(data)==1
  l=data[0];assert l[0]=='waitobserved'
  j=l.index('budget');t,k=map(int,l[1:3])
  known=[(49,P)]+list(zip(map(int,l[3:j:2]),map(int,l[4:j:2])))
  v=s.after_white(*a.ent(t,k))
  assert tuple(map(int,l[j+1:j+3]))==(v.d,v.q)
  tested+=1
  if l[j+3]=='PASS':
   f,to=map(int,l[j+4:j+6]);audit.safe_observed(v,known,f,to);passed+=1
 print('Other Qxc6/Ba5 observations',passed,'/',tested,'positive')
if __name__=='__main__':
 import sys
 verify(Path(sys.argv[1]) if len(sys.argv)>1 else root/'logs')
