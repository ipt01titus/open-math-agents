"""Reconstruct the legal predecessor and check each candidate fixed reply.
The input includes every legal response to Rxb8+, apart from Nd8 (the
66 prior trees already disprove it for exactly these positions)."""
from pathlib import Path
import chess,json,importlib.util,sys
root=Path(__file__).resolve().parents[2]
src=root/'ChessBlackTwentyOne/logs/targets'
rows={r['id']:r for f in src.glob('samples-*.json') for r in json.loads(f.read_text())}
ids={int(l.split()[1]) for l in (src/'w1.log').read_text().splitlines() if ' WIN ' in l}
spec=importlib.util.spec_from_file_location('seed',root/'ChessBlackTwenty/experiments/nd8_samples.py')
a=importlib.util.module_from_spec(spec);spec.loader.exec_module(a)
out=Path(sys.argv[1]);out.mkdir(parents=True,exist_ok=True)
data=[];reply_sets={};direct=0
for i in sorted(ids):
 r=rows[i];b=chess.Board()
 for u in r['history'][:-2]:b.push_uci(u)
 assert not b.turn and b.is_check()
 ms=sorted(m.uci() for m in b.legal_moves)
 assert 'c6d8' in ms
 reply_sets[i]=ms
 for j,u in enumerate(ms):
  if u=='c6d8':continue
  b.push_uci(u)
  # Save exact histories: useful for independent losing certificates.
  rec=dict(id=10*i+j,source=i,reply=u,d=4,q=2,fen=b.fen(),
           history=[x.uci() for x in b.move_stack],event=r['event'])
  data.append(rec)
  if u=='c6b8':
   m=chess.Move.from_uci('b3b8')
   if b.is_legal(m):
    b.push(m);direct+=int(b.is_checkmate());b.pop()
  b.pop()
print(len(ids),'predecessors;',len(data),'fixed challenges;',direct,'immediate Rcxb8 mates against Nxb8',flush=True)
(out/'records.json').write_text(json.dumps(data,separators=(',',':'))+'\n')
(out/'legal.json').write_text(json.dumps(reply_sets,separators=(',',':'))+'\n')
for j in range(6):(out/f'in{j}').write_text('\n'.join(a.packed(r) for r in data[j::6])+'\n')
