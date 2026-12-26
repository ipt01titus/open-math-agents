"""Audit exact lower-move geometry, family coverage, sample identities.
The recursive abstract searches are replayed in C++, not in Lean.
Python-chess independently checks geometry and every terminal sample."""
import chess,csv,json
from pathlib import Path
from collections import Counter
import importlib.util
root=Path(__file__).resolve().parent
logs=root/'logs'
p=root.parent/'ChessBlackTwenty/audit_pairs.py'
ns={'__file__':str(p)}
exec(p.read_text().split('for q in (38,47):')[0],ns)
base=ns['base'];exits=ns['exits'];move=ns['checked_move']
a=ns['a'];R,B,Q,P=a.R,a.B,a.Q,a.P
def obs(q):return {49:P,41:R,32:B,**({q:Q} if q>=0 else {})}
def options(s,v):return {(i,t) for i,k in v.items() for t in exits(s,v,i,k)}
def moved(v,i,t):
 x=dict(v)
 if i>=0:x[t]=x.pop(i)
 return x
def rows(p):
 return [l.split() for l in p.read_text().splitlines() if l.strip()]
def collect(d,prefix='result'):
 return [l for f in (logs/d).glob('*.log') for l in rows(f) if l[0]==prefix]
required=set()
for q in (38,47):
 required|={(q,i,t) for i,t in options(base,obs(q))}
 required.add((q,-1,-1))
assert len(required)==41
g0={tuple(map(int,l[1:4])):l for l in collect('bounded0')}
assert set(g0)==required and len(collect('bounded0'))==41
for (q,i,t),l in g0.items():
 assert l[4:9]==['0','PASS','reply','10','18'] and l[l.index('stopped')+1]=='0'
 a.safe_observed(base,list(moved(obs(q),i,t).items()),10,18)
g1={tuple(map(int,l[1:4])):l for l in collect('bounded1')}
old=set()
for q,name in [(38,'g4'),(47,'h3')]:
 for l in rows(root.parent/'ChessBlackTwenty/logs/nd8'/f'{name}-root-changed-partial.log'):
  if l[0]=='root-changed' and l[4]=='PASS':
   old.add((q,int(l[1]),int(l[3])))
assert len(old)==18 and set(g1)==required-old
assert all(l[4:9]==['1','PASS','reply','10','18'] and l[l.index('stopped')+1]=='0' for l in g1.values())
print('Exact immediate root waits:',len(required),'all PASS with 0 further lower moves;')
print(len(g1),'PASS with 1 further lower move, plus',len(old),'previous independent unbounded certificates.')

# Confirm two potential shuttles for each original queen and exact
# coverage of lower changed observations in every passed pair.
for q in (38,47):
 for f,t in [(7,6),(11,2)]:
  ls=rows(logs/'families'/f'{q}-10-18-{f}-{t}.log')
  res=[l for l in ls if l[:2]==['result','PASS']]
  assert len(res)==1 and res[0][2:8]==['family','2','calls','0','cap','0']
  first=move(base,obs(q),10,18);second=move(first,obs(q),f,t)
  assert move(second,obs(q),t,f).b.board_fen()==first.b.board_fen()
  for ph,s in enumerate((first,second)):
   l=next(l for l in ls if l[:4]==['family-local',str(ph),str(q),'PASS'])
   expected=options(s,obs(q))
   queen={t for i,t in expected if i==q}
   other={(i,t) for i,t in expected if i!=q}
   independent={int(l[2]) for l in ls if l[:2]==['independent-wait',str(ph)]}
   assert queen==independent
   assert int(l[l.index('events')+1])>=len(s.events())-1
   assert int(l[l.index('other')+1])==len(other)
   assert int(l[l.index('queen')+1])==len(queen)
  print('Unlimited pair:',q,f,t,'two phases PASS, all queen and nonqueen moves counted.')
first=base.after_black(10,18);second=first.after_black(11,2);third=second.after_black(2,1)
assert (third.d,third.q,len(third.w))==(4,2,0)
assert any(l[:2]==['result','PASS'] and l[l.index('cuts')+1]=='0' for l in rows(logs/'chain/2-generic.log'))
print('Three-step chain geometry and independent trade hold PASS.')

# Complete roots of the acyclic chain; no partial log is counted.
chain_results={}
for f in (logs/'chain').glob('batch*.log'):
 ls=rows(f)
 assert ['trade','PASS'] in ls
 start=0
 for i,l in enumerate(ls):
  if l[0]=='root':start=i
  if l[0]=='result' and l[2]=='PASS':
   q=int(l[1]);v=obs(q);segment=ls[start:i+1]
   assert segment[0]==['root',str(q)]
   required_changes=options(first,v)
   got={(int(x[1]),int(x[2])) for x in segment if x[0]=='stage0-wait' and x[3]=='PASS'}
   assert got==required_changes,(q,got,required_changes)
   assert not any(x[0]=='stage0-wait' and x[3]=='OPEN' for x in segment)
   assert any(x[0]=='nonwait' and x[3]=='0' for x in segment)
   chain_results[q]=True
   a.safe_observed(base,list(v.items()),10,18)
print('Acyclic completed roots:',sorted(chain_results))
covered={k for k in required if k in old or k[1]==-1 or (k[1]==k[0] and (k[2] in chain_results or -1 in chain_results))}
print('Unbounded root wait coverage:',len(covered),'/',len(required),'remaining',sorted(required-covered))
assert len(covered)==len(required)
assert set(chain_results)>={-1}
rr=collect('rooks')
assert len(rr)==9 and {int(l[1]) for l in rr}=={41}|{t for i,t in options(first,obs(-1)) if i==41}
for l in rr:
 assert l[2]=='PASS' and l[l.index('cap')+1]=='0' and l[l.index('cuts')+1]=='0'
 r=int(l[1]);a.safe_observed(first,list({49:P,r:R,32:B}.items()),11,2)
print('Queen-unobserved chain: all 9 possible remaining-rook locations independently classified PASS.')
print('Independent single-attacker geometry tests:',a.checks)

records={int(x['id']):x for x in csv.DictReader(open(root.parent/'ChessBlackTwenty/logs/samples.tsv'),delimiter='\t')}
assert len(records)==619
def check_rows(ls,w,depth=None):
 seen={}
 for l in ls:
  i,c,d,q,v=map(int,l[1:6]);r=records[i]
  assert i not in seen and q==int(r['q']) and w==v
  assert d==int(r['d']) if depth is None else d==depth
  b=chess.Board(r['fen']);assert int(b.turn)==c
  if l[6]=='SAFE' and c==0 and l[7]!='-':assert chess.Move.from_uci(l[7]) in b.legal_moves
  assert l[6] in ('SAFE','WIN','UNKNOWN')
  seen[i]=l
 return seen
older={int(l[1]):l for f in (root.parent/'ChessBlackTwenty/logs/exact2').glob('*.log') for l in rows(f) if l[0]=='case'}
remaining={i for i,l in older.items() if l[6]=='UNKNOWN'}
assert len(older)==266 and len(remaining)==48
new=check_rows(collect('exact2','case'),2)
diff=check_rows(collect('difference','case'),2)
assert set(new)==set(diff)==remaining
assert all(l[6]=='SAFE' and l[l.index('cuts')+1]=='0' for l in [*new.values(),*diff.values()])
print('Former 48/48 UNKNOWN -> SAFE with both exact-key variants. All 266 d=3 samples now SAFE for w=2.')
print('Visits: dominance',sum(int(l[9]) for l in new.values()),'vs exact-budget cache',sum(int(l[9]) for l in diff.values()))
terminal=check_rows(collect('terminal','case'),0,1)
assert set(terminal)==set(records)
def mate_white(b,q):
 for m in list(b.legal_moves):
  if chess.square_rank(m.to_square)<4 or b.is_capture(m)>q:continue
  b.push(m);win=b.is_checkmate();b.pop()
  if win:return True
 return False
def brute(b,q):
 if b.turn==chess.WHITE:return not mate_white(b,q)
 if b.is_checkmate():return False
 ms=list(b.legal_moves)
 if not ms:return True
 for m in ms:
  b.push(m);s=not mate_white(b,q);b.pop()
  if s:return True
 return False
for i,l in terminal.items():
 b=chess.Board(records[i]['fen'])
 assert brute(b,int(l[4]))==(l[6]=='SAFE'),(i,b.fen())
print('All 619 exact terminal verdicts independently matched by python-chess.')
four=check_rows(collect('concrete4','case'),2)
assert all(int(records[i]['d'])==4 for i in four)
print('d=4 samples at w=2:',len(four),'/',353,'reported',dict(Counter(l[6] for l in four.values())))

# Replay every expanded target sample history, including draw legality.
target={r['id']:r for f in (logs/'targets').glob('samples-*.json') for r in json.loads(f.read_text())}
assert set(target)==set(range(160))
assert Counter(r['event'] for r in target.values())=={'e4a8':80,'c4c7':80}
for i,r in target.items():
 b=chess.Board();d=q=0
 h=r['history']
 for u in h:
  assert not b.is_game_over(claim_draw=False)
  if not b.turn:assert not b.can_claim_draw()
  m=chess.Move.from_uci(u);assert b.is_legal(m)
  if b.turn and m.to_square>=32:d+=1;q+=b.is_capture(m)
  b.push(m)
 assert not b.turn and not b.can_claim_draw() and b.fen()==r['fen']
 assert d+r['d']==6 and q+r['q']==4
 assert h[-2]=='c6d8' and h[-1]==r['event']
records=target
t0=check_rows(rows(logs/'targets/w0.log'),0)
t1=check_rows(rows(logs/'targets/w1.log'),1)
assert set(t0)==set(t1)==set(target)
assert all(l[l.index('cuts')+1]=='0' for l in [*t0.values(),*t1.values()])
assert {i for i,l in t0.items() if l[6]=='WIN'}<={i for i,l in t1.items() if l[6]=='WIN'}
print('All 160 new target histories legal and draw-free. Exact verdicts W=0,1:',
      dict(Counter(l[6] for l in t0.values())),dict(Counter(l[6] for l in t1.values())))

# Reconstructed exact initial legal reply, with the original 4/2 budget.
spec=importlib.util.spec_from_file_location('adaptive',root/'experiments/prepare_adaptive.py')
prep=importlib.util.module_from_spec(spec);spec.loader.exec_module(prep)
records={r['id']:r for r in prep.arr}
assert set(records)=={i for i,l in t1.items() if l[6]=='WIN'}
for j in range(3):
 assert (logs/'adaptive'/f'in{j}').read_text()=='\n'.join(prep.a.packed(r) for r in prep.arr[j::3])+'\n'
ad=check_rows([l for f in (logs/'adaptive').glob('in*.log') for l in rows(f)],1)
assert set(ad)==set(records)
retry=check_rows(rows(logs/'adaptive/retry.log'),1)
assert set(retry)=={i for i,l in ad.items() if l[6]=='UNKNOWN'}
assert (logs/'adaptive/retry').read_text()=='\n'.join(prep.a.packed(records[i]) for i in retry)+'\n'
ad.update(retry)
assert all(l[6]=='SAFE' and l[l.index('cuts')+1]=='0' for l in ad.values())
print('Adaptive reply before Nd8, W=1, d=4,q=2:',len(ad),'/',len(records),'SAFE',dict(Counter(l[7] for l in ad.values())))
