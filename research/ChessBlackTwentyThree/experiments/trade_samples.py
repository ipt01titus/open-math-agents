"""Enumerate every legal lower-half move of the previous 66 Qd8 roots.
Only unchanged upper core moves are included. Test a fixed Qd8xb8
response; a WIN refutes that waiting policy, not the original H2."""
from pathlib import Path
import sys,json,importlib.util
import chess
P=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(P/'ChessBlackTwentyTwo'))
from audit import records,results
spec=importlib.util.spec_from_file_location('nd',P/'ChessBlackTwenty/experiments/nd8_samples.py');a=importlib.util.module_from_spec(spec);spec.loader.exec_module(a)
out=Path(sys.argv[1]);out.mkdir(parents=True,exist_ok=True)
family=sys.argv[2] if len(sys.argv)>2 else 'fixed'
fixed=records(family);ids=sorted(results('qd8w2')) if family=='fixed' else sorted(fixed)
data=[];parents=[];nondraw=0;notlegal=0
for i in ids:
 r=fixed[i];b=chess.Board()
 for u in r['history']:b.push_uci(u)
 assert b.fen()==r['fen'] and b.turn
 for m in sorted(b.legal_moves,key=lambda m:m.uci()):
  if m.from_square>=32 or m.to_square>=32:continue
  b.push(m)
  if b.is_game_over(claim_draw=False) or b.can_claim_draw():b.pop();nondraw+=1;continue
  j=len(parents);ms=sorted(x.uci() for x in b.legal_moves)
  parents.append(dict(id=j,source=i,wait=m.uci(),fen=b.fen(),history=[x.uci() for x in b.move_stack],legal=ms,d=4,q=2))
  t=chess.Move.from_uci('d8b8')
  if not b.is_legal(t):b.pop();notlegal+=1;continue
  b.push(t)
  data.append(dict(id=j,source=i,wait=m.uci(),fen=b.fen(),d=4,q=2,history=[x.uci() for x in b.move_stack]))
  b.pop();b.pop()
(out/'records.json').write_text(json.dumps(data,separators=(',',':'))+'\n')
(out/'parents.json').write_text(json.dumps(parents,separators=(',',':'))+'\n')
for j in range(3):(out/f'in{j}').write_text('\n'.join(a.packed(r) for r in data[j::3])+'\n')
print(f'{len(ids)} roots; {len(parents)} live unchanged-core waits; {len(data)} legal Qxb8; {notlegal} illegal; {nondraw} ended or claimable',flush=True)
