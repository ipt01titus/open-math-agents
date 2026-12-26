"""Generate exact-rule Lean replay from all 66 previous mate tree records.
No search result is inserted as an axiom. Executable verification
enumerates the actual formal rules' legal replies and checks every leaf.
"""
from pathlib import Path
import chess,json,sys
kinds={1:'pawn',2:'knight',3:'bishop',4:'rook',5:'queen',6:'king'}
def boollean(x):return 'true' if x else 'false'
def pos(r):
 b=chess.Board(r['fen'])
 pcs=[]
 for s in chess.SQUARES:
  p=b.piece_at(s)
  pcs.append('none' if p is None else 'some ⟨.'+('white' if p.color else 'black')+', .'+kinds[p.piece_type]+'⟩')
 flags=[b.has_kingside_castling_rights(True),b.has_queenside_castling_rights(True),b.has_kingside_castling_rights(False),b.has_queenside_castling_rights(False)]
 ep='none' if b.ep_square is None else f'(some (squareN {b.ep_square}))'
 return 'positionN #[\n  '+',\n  '.join(', '.join(pcs[i:i+8]) for i in range(0,64,8))+'\n] .'+('white' if b.turn else 'black')+' '+' '.join(map(boollean,flags))+' '+ep
def mv(s):
 m=chess.Move.from_uci(s)
 pr='' if not m.promotion else f' (some .{kinds[m.promotion]})'
 return f'moveN {m.from_square} {m.to_square}{pr}'
def tree(t):
 a=[]
 for r,sub in t.items():
  assert len(sub)==1
  m,child=next(iter(sub.items()))
  a.append(f'({mv(r)}, {mv(m)}, {tree(child)})')
 return '.node ['+', '.join(a)+']'
hdr='import MateChecker\nopen ChessB7Rules ChessStaticThreshold\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n'
def defs(w):
 i=w['id'];r=rs[i];return f'def pos{i} : Position :=\n  {pos(r)}\ndef tree{i} : MateCert :=\n  {tree(w["tree"])}\n'
def expression(w):
 i=w['id'];r=rs[i];d,q,v=r['d'],r['q'],w['w']
 return f'mateCheck {d+v} pos{i} {d} {q} {v} tree{i}'
if __name__ == "__main__":
    root=Path(__file__).resolve().parents[2]
    src=root/'ChessBlackTwentyOne/logs/targets';out=Path(sys.argv[1])
    out.mkdir(parents=True,exist_ok=True)
    rs={r['id']:r for f in src.glob('samples-*.json') for r in json.loads(f.read_text())}
    ws=sorted([r for f in src.glob('witnesses-*.json') for r in json.loads(f.read_text())],key=lambda r:r['id'])
    assert len(ws)==66
    for g in range(6):
     a=ws[g::6]
     s=hdr+'\n'+''.join(defs(w)+'\n' for w in a)
     s+='\n'.join(f'#eval IO.println ("case {w["id"]} " ++ toString ({expression(w)}))' for w in a)+'\n'
     (out/f'MateSamples{g}.lean').write_text(s)
