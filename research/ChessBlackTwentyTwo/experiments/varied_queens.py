"""Stress-test Qd8 on legal stacks with varying White queen square.
Includes preparation histories, not just artificial exterior placements."""
import chess,json,random,sys,importlib.util
from pathlib import Path
from collections import Counter
root=Path(__file__).resolve().parents[2]
spec=importlib.util.spec_from_file_location('seed',root/'ChessBlackTwenty/experiments/nd8_samples.py')
a=importlib.util.module_from_spec(spec);spec.loader.exec_module(a)
rng=random.Random(20261228);limit=int(sys.argv[1]);out=Path(sys.argv[2]);out.mkdir(parents=True,exist_ok=True)
old=[r for f in (root/'ChessBlackTwentyOne/logs/targets').glob('samples-*.json') for r in json.loads(f.read_text())]
seeds=[a.b0.copy()];seen=set()
for r in sorted(old,key=lambda r:len(r['history'])):
 h=r['history'][:-5]
 b=chess.Board()
 for u in h:b.push_uci(u)
 if b.board_fen() in seen:continue
 seen.add(b.board_fen());seeds.append(b)
 if len(seeds)>=30:break
def prep(target):
 b=rng.choice(seeds).copy()
 for j in range(rng.randint(10,48)):
  p=next(iter(b.pieces(chess.QUEEN,True)))
  ms=[m for m in b.legal_moves if m.to_square<32 and m.from_square not in a.fixed
      and (p!=target or m.from_square!=p)]
  rng.shuffle(ms)
  ms.sort(key=lambda m:(p!=target and m.from_square==p and m.to_square==target,
                       p!=target and m.from_square==target),reverse=True)
  for m in ms:
   c=a.advance(b,m)
   if c is not None:
    z=a.shuttle(c)
    if z is not None:b=z;break
  else:break
 return b
data=[];unique=set()
for target in range(32):
 if target in a.fixed:continue
 n=0
 for repeat in range(1500):
  if n>=limit:break
  b=prep(target)
  if b.piece_at(target)!=chess.Piece(chess.QUEEN,True):continue
  for u in ['b4b7','a8b8' if b.piece_type_at(chess.A8)==chess.ROOK else 'c8b8','b7b8','d7d8']:
   b=a.advance(b,u)
   if b is None:break
  if b is None or b.board_fen() in unique:continue
  unique.add(b.board_fen());data.append(dict(id=len(data),fen=b.fen(),d=4,q=2,
    queen=chess.square_name(target),history=[m.uci() for m in b.move_stack]))
  n+=1
 print(chess.square_name(target),n,flush=True)
(out/'records.json').write_text(json.dumps(data,separators=(',',':'))+'\n')
for i in range(6):(out/f'in{i}').write_text('\n'.join(a.packed(r) for r in data[i::6])+'\n')
print('total',len(data))
