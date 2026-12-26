"""Enumerate the complete alternative reply set at every refuted trade."""
from pathlib import Path
import sys,json,importlib.util,chess
P=Path(__file__).resolve().parents[2]
spec=importlib.util.spec_from_file_location('nd',P/'ChessBlackTwenty/experiments/nd8_samples.py');a=importlib.util.module_from_spec(spec);spec.loader.exec_module(a)
p=Path(sys.argv[1]);out=Path(sys.argv[2]);out.mkdir(exist_ok=True,parents=True)
ids={x['id'] for x in json.load(open(p/'witnesses.json'))}
parents={r['id']:r for r in json.load(open(p/'parents.json')) if r['id'] in ids}
rows=[]
for i,r in sorted(parents.items()):
 b=chess.Board()
 for u in r['history']:b.push_uci(u)
 assert b.fen()==r['fen']
 for j,m in enumerate(sorted(b.legal_moves,key=lambda m:m.uci())):
  b.push(m)
  rows.append(dict(id=100*i+j,source=i,reply=m.uci(),fen=b.fen(),d=4,q=2,history=[x.uci() for x in b.move_stack]))
  b.pop()
(out/'records.json').write_text(json.dumps(rows,separators=(',',':'))+'\n')
for j in range(3):(out/f'in{j}').write_text('\n'.join(a.packed(r) for r in rows[j::3])+'\n')
# Full Black decisions from the exact same 39 legal parents.
for j in range(3):(out/f'parent{j}').write_text('\n'.join(a.packed(r) for r in list(parents.values())[j::3])+'\n')
print(len(parents),'parents;',len(rows),'fixed alternatives',flush=True)
