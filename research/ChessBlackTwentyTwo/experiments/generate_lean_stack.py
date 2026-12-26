"""Generate kernel proofs using the earlier general stacked-mate theorem.
The source is the reconstructed fixed Nxb8 reply from each legal sample."""
from pathlib import Path
import chess,json,sys
records=json.load(open(sys.argv[1]));out=Path(sys.argv[2]);out.mkdir(parents=True,exist_ok=True)
rs=sorted((r for r in records if r['reply']=='c6b8'),key=lambda r:r['source'])
assert len(rs)==66
ks={1:'pawn',2:'knight',3:'bishop',4:'rook',5:'queen',6:'king'}
def pos(r):
 b=chess.Board(r['fen']);pcs=[]
 for s in chess.SQUARES:
  p=b.piece_at(s)
  pcs.append('none' if p is None else 'some ⟨.'+('white' if p.color else 'black')+', .'+ks[p.piece_type]+'⟩')
 flags=[b.has_kingside_castling_rights(True),b.has_queenside_castling_rights(True),b.has_kingside_castling_rights(False),b.has_queenside_castling_rights(False)]
 ep='none' if b.ep_square is None else f'(some (squareN {b.ep_square}))'
 return 'positionN #[\n  '+',\n  '.join(', '.join(pcs[i:i+8]) for i in range(0,64,8))+'\n] .white '+' '.join(str(x).lower() for x in flags)+' '+ep
hdr='import StackRefute\nopen ChessB7Rules ChessStaticThreshold ChessB7Decisions\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n'
def proof(r):
 i=r['source']
 return f'''def nxb{i} : Position :=
  {pos(r)}
theorem nxb_fail{i} : ¬ FiniteRounds nxb{i} 4 2 0 := by
  apply immediate_stack_refutes nxb{i} (moveN 17 57) 0 4 2 0
  · decide
  · decide
  · decide
  · decide
  · rfl
  · apply stack_matches_by
    · unfold ChessB7Retreat.upper
      decide
    · decide
    · unfold ChessB7Retreat.upper
      decide
#print axioms nxb_fail{i}
'''
for g in range(6):(out/f'StackSamples{g}.lean').write_text(hdr+''.join(proof(r)+'\n' for r in rs[g::6]))
(out/'OneStack.lean').write_text(hdr+proof(rs[0]))
