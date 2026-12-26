"""Complete mate trees against Qxb8 after a lower move, independent
of both C++ solvers. Verify every Black defence and earlier draw."""
from pathlib import Path
import chess,json,sys,importlib.util
from collections import Counter
P=Path(__file__).resolve().parents[2]
spec=importlib.util.spec_from_file_location('prev',P/'ChessBlackTwentyOne/experiments/target_witnesses.py')
a=importlib.util.module_from_spec(spec);spec.loader.exec_module(a)
def validate(r,t):
 b=chess.Board();d=q=0
 for u in r['history']:
  assert not b.is_game_over(claim_draw=False)
  if not b.turn:assert not b.can_claim_draw()
  m=chess.Move.from_uci(u);assert b.is_legal(m)
  if b.turn and m.to_square>=32:d+=1;q+=b.is_capture(m)
  b.push(m)
 assert b.fen()==r['fen'] and d==q==2 and b.turn
 nodes=0;leaves=[]
 def walk(t,d,q):
  nonlocal nodes
  nodes+=1
  assert d<=6 and q<=4 and b.is_valid()
  if not t:
   assert not b.turn and b.is_checkmate()
   leaves.append((d,q));return
  assert not b.is_game_over(claim_draw=False)
  legal={m.uci():m for m in b.legal_moves}
  if b.turn:assert len(t)==1 and set(t)<=set(legal)
  else:assert set(t)==set(legal) and not b.can_claim_draw()
  for u,z in t.items():
   m=legal[u];l=int(b.turn and m.to_square>=32)
   if b.turn:assert l
   c=l*int(b.is_capture(m));b.push(m);walk(z,d+l,q+c);b.pop()
 walk(t,d,q)
 return dict(nodes=nodes,leaves=len(leaves),max_landings=max(x[0] for x in leaves),max_captures=max(x[1] for x in leaves))
if __name__ == "__main__":
 p=Path(sys.argv[1]);out=Path(sys.argv[2])
 records={r['id']:r for r in json.load(open(p/'records.json'))}
 win={int(l.split()[1]) for f in p.glob('in*.log') for l in f.read_text().splitlines() if l.startswith('case ') and ' WIN ' in l}
 data=[]
 for i in sorted(win):
  r=records[i];t=a.generate(chess.Board(r['fen']),4,2,0)
  assert t is not None
  info=validate(r,t)
  data.append(dict(id=i,source=r['source'],reply=r.get('reply','d8b8'),wait=r.get('wait'),fen=r['fen'],first=next(iter(t)),tree=next(iter(t.values())),summary=info))
  print('PASS',i,r['source'],info,flush=True)
 out.write_text(json.dumps(data,separators=(',',':'))+'\n')
 print('TOTAL',len(data),'first',Counter(t['first'] for t in data),'waits',Counter(t['wait'] for t in data),flush=True)
