"""Reproduce all concrete histories; audit the finite search coverage.

Optional --engine compares C++ legal moves and all their child states
against python-chess for every sampled board and two random descendants.
It does not independently replay every node of the deeper minimax proof.
"""
import argparse,collections,hashlib,importlib.util,json,random,subprocess,tempfile
from pathlib import Path
import chess
root=Path(__file__).resolve().parent
parser=argparse.ArgumentParser()
parser.add_argument('--engine')
args=parser.parse_args()
spec=importlib.util.spec_from_file_location('nd8_samples',root/'experiments/nd8_samples.py')
a=importlib.util.module_from_spec(spec);spec.loader.exec_module(a)
for _ in range(360):a.attacks(a.walk())
data={r['id']:r for r in a.rows}
assert len(data)==619 and collections.Counter(r['d'] for r in data.values())=={3:266,4:353}
tsv=(root/'logs/samples.tsv').read_text().splitlines()
assert len(tsv)==620
boardlist=[]
for l in tsv[1:]:
 i,d,q,event,hsh,fen=l.split('\t');i=int(i);r=data[i]
 assert (int(d),int(q),event,fen)==(r['d'],r['q'],r['event'],r['fen'])
 assert hsh==hashlib.sha256(' '.join(r['history']).encode()).hexdigest()
 b=chess.Board();d=q=0
 h=r['history'];assert h[1:10:2]==['b8c6','d7d6','c8e6','g8f6','d8d7']
 end=h[-5:] if r['d']==3 else h[-4:]
 assert end[:4] in [['b4b7','a8b8','b7b8','c6d8'],['b4b7','c8b8','b7b8','c6d8']]
 assert all(u in ('a8c8','c8a8') for u in h[11:len(h)-len(end):2])
 for u in h:
  assert not b.is_game_over(claim_draw=False)
  if not b.turn:assert not b.can_claim_draw()
  m=chess.Move.from_uci(u);assert b.is_legal(m)
  if b.turn and m.to_square>=32:d+=1;q+=b.is_capture(m)
  b.push(m)
 assert b.fen()==fen and d+r['d']==6 and q+r['q']==4
 assert b.is_valid();boardlist.append(b)

def read_logs(folder,wait):
 out={}
 for f in (root/'logs'/folder).glob('*.log'):
  for l in f.read_text().splitlines():
   x=l.split();assert x[0]=='case'
   i,c,d,q,w=map(int,x[1:6]);r=data[i]
   assert i not in out and (d,q,w,c)==(r['d'],r['q'],wait,int(chess.Board(r['fen']).turn))
   status=x[6];assert status in ('SAFE','WIN','UNKNOWN')
   assert x[8]=='visits' and int(x[9])>0 and x[10]=='cuts'
   if status=='SAFE':
    assert int(x[11])==0
    if not c:assert chess.Board(r['fen']).is_legal(chess.Move.from_uci(x[7]))
   out[i]=status
 return out
zero=read_logs('exact0',0);one=read_logs('exact1',1);retry=read_logs('exact1retry',1);two=read_logs('exact2',2)
assert set(zero)==set(data)==set(one)
assert all(x=='SAFE' for x in zero.values())
assert set(retry)=={i for i in one if one[i]=='UNKNOWN'} and all(x=='SAFE' for x in retry.values())
one.update(retry)
assert all(x=='SAFE' for x in one.values())
assert set(two)=={i for i in data if data[i]['d']==3}
print('Histories, FENs, budget counts, legal witnessed first moves and all IDs: PASS')
print('W=0',collections.Counter(zero.values()),'W=1',collections.Counter(one.values()),
      'W=2 (immediate a5/d5 only)',collections.Counter(two.values()))
if args.engine:
 rng=random.Random(2220)
 proc=subprocess.Popen([args.engine],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True,bufsize=1)
 count=0;positions=0
 def packed(b):
  mirror=lambda v:sum(1<<(s^56) for s in chess.scan_forward(v))
  rights=(1 if b.has_queenside_castling_rights(False) else 0)|(2 if b.has_kingside_castling_rights(False) else 0)|(4 if b.has_queenside_castling_rights(True) else 0)|(8 if b.has_kingside_castling_rights(True) else 0)
  return [mirror(b.occupied_co[c]) for c in (False,True)]+[mirror(b.pieces_mask(k,False)|b.pieces_mask(k,True)) for k in chess.PIECE_TYPES]+[-1 if b.ep_square is None else b.ep_square^56,rights]
 def check(b):
  global count,positions
  proc.stdin.write(' '.join(map(str,[positions,int(b.turn),0,0,*packed(b)]))+'\n');proc.stdin.flush()
  actual={}
  while True:
   l=proc.stdout.readline().strip()
   if l=='end':break
   assert l
   u,*p=l.split();assert u not in actual;actual[u]=list(map(int,p))
  wanted={}
  for m in b.legal_moves:
   child=b.copy(stack=False);child.push(m);wanted[m.uci()]=packed(child)
  assert actual==wanted,(b.fen(),set(actual)^set(wanted))
  count+=len(wanted);positions+=1
 for b in boardlist:
  check(b)
  for _ in range(2):
   ms=list(b.legal_moves)
   if not ms:break
   b=b.copy(stack=False);b.push(rng.choice(ms));check(b)
 proc.stdin.close();assert proc.wait()==0
 print('Independent legal move and child-state checks:',positions,'positions,',count,'transitions')
