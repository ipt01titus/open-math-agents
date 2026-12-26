"""Rewind all earlier Nd8 root samples (Qg4/Qh3) and try Qd8.
The source is reproducible with nd8_samples.py DIR 360."""
from pathlib import Path
import chess,json,sys,importlib.util
root=Path(__file__).resolve().parents[2]
spec=importlib.util.spec_from_file_location('seed',root/'ChessBlackTwenty/experiments/nd8_samples.py')
a=importlib.util.module_from_spec(spec);spec.loader.exec_module(a)
data=[]
for r in json.load(open(sys.argv[1])):
 if r['event']!='Nd8':continue
 b=chess.Board()
 for u in r['history'][:-1]:b.push_uci(u)
 assert b.turn==chess.BLACK and b.is_check()
 m=chess.Move.from_uci('d7d8');assert b.is_legal(m)
 b.push(m)
 data.append(r|dict(fen=b.fen(),history=[x.uci() for x in b.move_stack],event='Qd8'))
assert len(data)==353
out=Path(sys.argv[2]);out.mkdir(parents=True,exist_ok=True)
(out/'records.json').write_text(json.dumps(data,separators=(',',':'))+'\n')
for i in range(3):(out/f'in{i}').write_text('\n'.join(a.packed(r) for r in data[i::3])+'\n')
