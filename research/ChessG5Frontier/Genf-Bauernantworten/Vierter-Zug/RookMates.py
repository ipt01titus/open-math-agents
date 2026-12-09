from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import chess,json,subprocess,sys
from TwoPly import position
p=Path(__file__).resolve().parent
bin=Path(sys.argv[1]).resolve()
def jobs():
 base=position('e4 e5 Qh5 c5 Qxe5+ Be7 Qxg7')
 for m in base.legal_moves:
  first=base.san(m)
  if first=='Bf6':continue
  b=base.copy();b.push(m);b.push_san('Qxh8')
  for r in b.legal_moves:
   d=b.copy(); san=b.san(r);d.push(r)
   yield dict(fourth=first,fifth=san,fen=d.fen(),prefix=''.join(m.uci() for m in d.move_stack))
def go(row):
 for name in ('Probe','ProbeIndependent'):
  proc=subprocess.run([str(bin/name),'W','3'],input=row['fen']+'\n',text=True,capture_output=True,check=True)
  a,z=(proc.stderr if name=='Probe' else proc.stdout).split();assert a=='0';v=int(z)
  if name=='Probe':
   row['mate']=v
   if v:row['paths']=[l.split('|')[-1].strip().split() for l in proc.stdout.splitlines()]
  else:assert row['mate']==v
 return row
with ThreadPoolExecutor(5) as pool, (p/'rook-mates.jsonl').open('w') as f:
 for row in pool.map(go,jobs()):print(json.dumps(row),file=f,flush=True)
