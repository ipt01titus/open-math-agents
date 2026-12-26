"""Audit the new two-phase Nd5/Ba5 certificates independently.

Enumerate the possible White event and exterior source geometry for
each explicit Nd5 pair and verify every initial move / shuttle against
all single admissible exterior attackers. For Ba5 verify all 3 arrival
sources, both outer rook shuttles, both inner Kxd8/Kc8 shuttles, and
the complete PASS/cut status of the replayed C++ certificates.
Recursive C++ subproofs are not re-proved in Lean or python-chess.
"""
import importlib.util
from pathlib import Path
import chess
root=Path(__file__).resolve().parent
spec=importlib.util.spec_from_file_location('b7prior',root.parent/'ChessBlackSixteen/audit.py')
a=importlib.util.module_from_spec(spec);spec.loader.exec_module(a)
P,N,B,R,Q,K=a.P,a.N,a.B,a.R,a.Q,a.K
sq,put,cls,unit=a.sq,a.put,a.cls,a.unit
base=a.a.root_b7(R).after_white(*a.inside(0,1,R)).after_black(18,3)
logs=root/'logs/nd8'
def lines(p):return [l.split() for l in p.read_text().splitlines() if l.strip()]
def sources(s,obs,t,k):
 b=s.b.copy(stack=False);st=s.stock.copy();b.turn=chess.WHITE
 for i,c in obs.items():
  assert not b.piece_at(sq(i));put(b,i,c)
  if unit(c):st[cls(c,i)]-=1;assert st[cls(c,i)]>=0
 found=set()
 for i in range(32,64):
  add=i not in obs
  if not add and obs[i]!=k:continue
  if add:
   if k==P and i>=56 or unit(k) and st[cls(k,i)]<=0:continue
   put(b,i,k)
  if any(m.to_square==sq(t) for m in b.generate_pseudo_legal_moves(from_mask=1<<sq(i),to_mask=1<<sq(t))):found.add(i)
  if add:b.remove_piece_at(sq(i))
 return found
def exits(s,obs,i,k):
 b=s.b.copy(stack=False);b.turn=chess.WHITE
 for p,c in obs.items():put(b,p,c)
 return {m.to_square^56 for m in b.generate_pseudo_legal_moves(from_mask=1<<sq(i),to_mask=0xffffffff) if m.promotion is None}
def checked_move(s,obs,f,t):
 a.safe_observed(s,list(obs.items()),f,t)
 r=s.copy();r.b.turn=chess.BLACK
 m=chess.Move(sq(f),sq(t));assert r.b.is_pseudo_legal(m)
 r.b.push(m);r.b.clear_stack();r.b.turn=chess.WHITE
 for j,(i,k) in enumerate(r.w):
  if i==t:r.w[j]=r.w[-1];r.w.pop();break
 return r
def phase_audit(rows,s,obs,no):
 nexts={};details={};changed=set()
 for l in rows:
  if l[0]=='next':
   key=tuple(map(int,l[1:5]));assert key not in nexts and l[5]=='PASS'
   nexts[key]=l[6:]
  elif l[0]=='source':
   key=tuple(map(int,l[1:5]));assert l[6]=='PASS' and l[9:11]==['cuts','0']
   details.setdefault(key,set()).add(int(l[5]))
  elif l[0]=='changed':
   assert int(l[1])==no and l[5]=='PASS' and l[8:10]==['cuts','0'];changed.add(tuple(map(int,l[2:5])))
 expected=s.events();expected.pop(a.wait())
 assert set(expected)<=set(nexts)
 for key,r in nexts.items():
  if r==['generic']:continue
  op,j,t,k=key
  if op==1:want={-2}
  elif op==2:want=sources(s,obs,t,k)
  elif op==3:want=exits(s,obs,t,k)
  else:raise AssertionError(key)
  assert want<=details.get(key,set()),(key,want,details.get(key,set()))
  assert int(r[0])==len(details.get(key,set())) and r[1]=='0'
 want={(i,k,t) for i,k in obs.items() for t in exits(s,obs,i,k)}
 assert want<=changed,(want-changed)
 return len(nexts),len(changed)

for q in (38,47):
 obs={49:P,41:R,32:B,q:Q}
 ns=sources(base,obs,27,N)-{33};bs=sources(base,obs,24,B)-{33}
 assert ns=={37,42,44} and bs=={42,51,60},(q,ns,bs)
 print('Queen',chess.square_name(sq(q)), 'Nd5 sources',sorted(ns),'Ba5 sources',sorted(bs))
 if q==38:
  p=checked_move(base.after_white(*a.ent(27,N)),obs,21,27)
  r=checked_move(p,obs,27,21)
  assert checked_move(r,obs,21,27).b.board_fen()==p.b.board_fen()
  for src in ns:
   ls=lines(logs/f'g4-Nd5-{src}-Nd5-Nf6.log')
   assert ls[-1][:6]==['pair','PASS','nonwait','1','1','changed'] and ls[-1][6:8]==['1','1']
   phases=[i for i,l in enumerate(ls) if l[0]=='phase']
   assert len(phases)==2
   starts=[i for i,l in enumerate(ls) if l[0]=='changed']
   first_changed=starts[0];second_changed=next(i for i in starts if ls[i][1]=='1')
   x=phase_audit(ls[phases[0]:phases[1]]+ls[first_changed:second_changed],p,obs,0)
   y=phase_audit(ls[phases[1]:first_changed]+ls[second_changed:],r,obs,1)
   print('  Nd5 exact source',src,'phase event/changed counts',x,y)
 else:
  ls=lines(logs/'h3-Nd5.log')
  assert {int(l[6]) for l in ls if l[0]=='source'}==ns
  for l in ls:
   if l[0]!='source':continue
   assert l[7:12]==['PASS','10','18','cuts','0']
   a.safe_observed(base.after_white(*a.ent(27,N)),list(obs.items()),10,18,
      frozenset((i,c) for i in {33,int(l[6])} for c in (N,B,R,Q)))
 # Ba5: all source exclusions are relaxed in the positive adaptive
 # proof, hence the identical aftermath for all three possible sources.
 p=checked_move(base.after_white(*a.ent(24,B)),obs,21,27)
 r=checked_move(p,obs,7,6)
 assert checked_move(r,obs,6,7).b.board_fen()==p.b.board_fen()
 for x in (p,r):
  y=x.after_white(*a.inside(0,3,R))
  # Independent legality and king-safety of the nested pair.
  k=checked_move(y,obs,4,3);c=checked_move(k,obs,3,2)
  assert checked_move(c,obs,2,3).b.board_fen()==k.b.board_fen()
 ls=lines(logs/f'{q}-Ba5.log')
 assert ls[-1][:2]==['result','PASS'] and ls[-1][ls[-1].index('cuts')+1]=='0'
 assert any(l==['outer-pair','PASS','shuttle','7','6'] for l in ls)
 sub=[l for l in ls if l[0]=='certified-subpair']
 assert len(sub)==2 and all(l[0:15]==['certified-subpair','d','2','q','1','n','1','extra','1','answer','4','3','shuttle','3','2'] for l in sub)
 print('  Ba5: outer Nd5/Rh8-g8 and inner Kxd8/Kd8-c8 shuttles verified')
print('Independent potential exterior-attack checks:',a.checks)
print('Two event types closed for both observed queens; earlier 96/99 becomes 98/99, conditional on the original stack.')
for q,name in [(38,'g4'),(47,'h3')]:
 obs={49:P,41:R,32:B,q:Q}
 required={(i,k,t) for i,k in obs.items() for t in exits(base,obs,i,k)}
 got={}
 for l in lines(logs/f'{name}-root-changed-partial.log'):
  if l[0]!='root-changed':continue
  key=tuple(map(int,l[1:4]));assert key in required and key not in got
  got[key]=l[4]
 good={k for k,v in got.items() if v=='PASS'}
 print('Root changed observations',name,len(good),'/',len(required),'PASS; unchanged-observation wait still open')
