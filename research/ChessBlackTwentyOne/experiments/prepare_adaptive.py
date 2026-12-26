"""Reconstruct the Black-to-move checked position before the erroneous
fixed ...Nd8 from each independently proven losing continuation.
Use exact same d=4, q=2, with one optional lower-half White move."""
from pathlib import Path
import chess,json,importlib.util,sys
root=Path(__file__).resolve().parents[1]
spec=importlib.util.spec_from_file_location('seed',root.parent/'ChessBlackTwenty/experiments/nd8_samples.py')
a=importlib.util.module_from_spec(spec);spec.loader.exec_module(a)
src=root/'logs/targets'
rows=sorted([r for f in src.glob('samples-*.json') for r in json.loads(f.read_text())],key=lambda r:r['id'])
ids={int(l.split()[1]) for l in (src/'w1.log').read_text().splitlines() if ' WIN ' in l}
arr=[]
for r in rows:
 if r['id'] not in ids:continue
 b=chess.Board()
 for u in r['history'][:-2]:b.push_uci(u)
 assert not b.turn and b.is_check()
 arr.append(r|dict(d=4,q=2,fen=b.fen()))
if __name__=='__main__':
 dest=Path(sys.argv[1]);dest.mkdir(exist_ok=True,parents=True)
 for i in range(3):(dest/f'in{i}').write_text('\n'.join(a.packed(r) for r in arr[i::3])+'\n')
