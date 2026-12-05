"""Generate closed Lean row tables and bounded kernel-check blocks for one certificate.
Run after VerifyTalTactics.py. Each output file uses only the project's verified Lean modules.
"""
import argparse
import json
from pathlib import Path
import chess
import chess.pgn

parser=argparse.ArgumentParser(description=__doc__)
parser.add_argument("case",choices=["F8","C8"])
parser.add_argument("output",type=Path)
args=parser.parse_args()
src=args.output
src.mkdir(parents=True,exist_ok=True)
folder=Path(__file__).resolve().parent
cert=json.loads((folder/"TalTacticalCertificates.json").read_text())
with (folder/"TalKristiansenSource.pgn").open() as pgn:
    board=chess.pgn.read_game(pgn).end().board()
board.pop()
line=["f5f8","a8f8","g6f8"] if args.case=="F8" else ["f5c8"]
for uci in line: board.push_uci(uci)
g=cert["rook_capture" if args.case=="F8" else "c8_capture"]
root=" ".join(board.fen(en_passant="fen").split()[:4])
states=[root]+sorted(set(g)-{root})
ix={p:i for i,p in enumerate(states)}
N=len(states)
modulePrefix="ChessTal"+args.case

def square(square):
    return f"({chess.square_file(square)},{chess.square_rank(square)})"

def mv(uci):
    move=chess.Move.from_uci(uci)
    promotion="none" if move.promotion is None else "some ."+chess.piece_name(move.promotion)
    return "⟨"+square(move.from_square)+","+square(move.to_square)+","+promotion+"⟩"

def pos(board):
    assert not board.castling_rights
    word=sum(" KQRBNPkqrbnp".index(pc.symbol())<<(4*s) for s,pc in board.piece_map().items())
    ep="none" if board.ep_square is None else "(some "+square(board.ep_square)+")"
    return f"ChessDefenseAdvance.packed {hex(word)} ."+("white" if board.turn else "black")+" false false false false "+ep
def savefile(name,body):(src/(name.replace('ChessTalF8',modulePrefix)+'.lean')).write_text(body.replace('ChessTalF8',modulePrefix)+'\n')
def binary(xs,l,u,step=1):
 if u-l==1:return xs[l]
 m=(l+u)//2;return f'(if i < {m*step} then '+binary(xs,l,m,step)+' else '+binary(xs,m,u,step)+')'
def splittree(xs,start):
 def tree(l,u):
  if u-l==1:return xs[l]
  m=(l+u)//2;return f'(if i < {start+m} then '+tree(l,m)+' else '+tree(m,u)+')'
 return tree(0,len(xs))
head='namespace ChessTalF8\nopen OMA.S_wp_first_move_advantage_in_chess ChessRankedTactics\nset_option maxHeartbeats 3200000\nset_option maxRecDepth 8192\n'
parts=[];chunk=512
for l in range(0,N,chunk):
 mod='ChessTalF8Data'+str(l);parts.append(mod)
 lines=['import ChessRankedTactics','import ChessDefenseAdvance',head];vals=[]
 for i in range(l,min(l+chunk,N)):
  f=states[i];d,es=g[f];b=chess.Board(f+' 0 1');k=b.king(b.turn)
  if b.is_checkmate():assert not es and b.turn and d==0
  else:
   legal={m.uci() for m in b.legal_moves}
   assert (set(es)==legal if b.turn else len(es)==1 and es[0] in legal)
  a=next(iter(b.checkers()),k);children=[]
  for u in es:
   b.push_uci(u);q=' '.join(b.fen(en_passant='fen').split()[:4]);b.pop();assert q in g and g[q][0]<d;children.append('('+mv(u)+','+str(ix[q])+')')
  vals.append('⟨'+pos(b)+','+str(d)+','+square(k)+','+square(a)+',['+','.join(children)+']⟩')
 groups=[]
 for o in range(0,len(vals),32):
  label='part'+str(l+o);groups.append(label+' i');lines.append(f'private def {label} (i : Nat) : Row := '+splittree(vals[o:o+32],l+o))
 ixpart=list(range(0,len(vals),32))
 def choose(lo,hi):
  if hi-lo==1:return groups[lo]
  mid=(lo+hi)//2;return f'(if i < {l+32*mid} then '+choose(lo,mid)+' else '+choose(mid,hi)+')'
 lines.append('def segment'+str(l)+' (i : Nat) : Row := '+choose(0,len(groups)));lines.append('end ChessTalF8');savefile(mod,'\n'.join(lines))
vals=[f'segment{i} i' for i in range(0,N,chunk)]
savefile('ChessTalF8Data','\n'.join('import '+m for m in parts)+'\n'+head+'def table (i : Nat) : Row := '+binary(vals,0,len(vals),chunk)+f'\ndef size := {N}\ndef test (i : Nat) := rowOK table size (table i)\nend ChessTalF8')
block=128;mods=[]
for l in range(0,N,block):
 r=min(l+block,N);mod='ChessTalF8Check'+str(l);mods.append(mod);lines=['import ChessTalF8Data',head]
 for k in range(l,r,8):
  lines.append(f'private theorem block{k} : ((List.range {min(8,r-k)}).map ({k} + ·)).all test = true := by decide +kernel')
 lines.append(f'theorem interval{l} (i : Nat) (lo : {l} ≤ i) (hi : i < {r}) : test i = true := by')
 for k in range(l,r,8):
  t=min(r,k+8);pad='    ' if t<r else '  '
  if t<r:lines.append(f'  by_cases b{k} : i < {t}')
  lines.append(('  · ' if t<r else pad)+f'apply List.all_eq_true.mp block{k}')
  lines.append(pad+f'exact List.mem_map.mpr ⟨i-{k},List.mem_range.mpr (by omega),by omega⟩')
 lines.append('end ChessTalF8');savefile(mod,'\n'.join(lines))
# Balanced interval splitting keeps the arithmetic context logarithmic.
def join(l,r,indent):
 if r-l==1:return [indent+f'exact interval{l*block} i (by omega) (by omega)']
 m=(l+r)//2;return [indent+f'by_cases cut{m} : i < {m*block}',indent+'·']+join(l,m,indent+'  ')+[indent+'·']+join(m,r,indent+'  ')
lines=['import '+m for m in mods]+[head,'theorem valid (i : Nat) (bound : i < size) : test i = true := by',f'  change i < {N} at bound']+join(0,len(mods),'  ')+['theorem forced : ChessTacticalTree.Forced .black 17 (table 0).p :=','  ChessRankedTactics.sound valid 0 (by decide)','#print axioms forced','end ChessTalF8'];savefile('ChessTalF8Verified','\n'.join(lines))
(src/(args.case+'-kernel-order.json')).write_text(json.dumps([[n.replace('ChessTalF8',modulePrefix) for n in group] for group in [parts,mods]]));print(N,len(parts),len(mods),flush=True)
