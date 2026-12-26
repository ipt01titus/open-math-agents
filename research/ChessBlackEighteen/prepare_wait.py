"""One uncharged move from the residual b2/b3/b4/a4 stack.
All sets are overapproximations; no unknown lower occupant is required
to be absent except a square vacated by a known move or the known empty b4.
"""
import json,sys
from itertools import product
from pathlib import Path
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent/'ChessBlackSeventeen'))
from audit_early import a,audit,P,N,B,R,Q,K,sq,cls,unit,chess

def cases():
 s=a.root_b7(R).after_white(*a.inside(0,1,R)).after_black(11,2).after_black(4,3)
 data={}
 for pin,heavy in ((B,R),(B,Q),(Q,R)):
  base={49:P,41:heavy,32:pin}
  b=s.b.copy(stack=False);b.turn=True
  for i,k in base.items():a.put(b,i,k)
  assert not b.piece_at(sq(33))
  def charge(obs,empty,move):
   bb=s.b.copy(stack=False);bb.turn=True
   for i,k in obs.items():a.put(bb,i,k)
   for t,k in ((18,Q),(24,B)):
    v=s.after_white(*a.ent(t,k))
    targets=audit.sources(s,t,k)
    st=s.stock.copy()
    for i,typ in obs.items():
     if unit(typ):st[cls(typ,i)]-=1
    for i in sorted(targets-set(empty)):
     if i in obs and obs[i]!=k:continue
     if i not in obs and st[cls(k,i)]<=0:continue
     if (k==B and a.cls(k,i)!=a.cls(k,t)):continue
     # Putative source could be known or unobserved, but the
     # complete known set and all upper pieces block the ray.
     c=bb.copy(stack=False);a.put(c,i,k)
     if not any(m.to_square==sq(t) for m in c.generate_pseudo_legal_moves(from_mask=1<<sq(i),to_mask=1<<sq(t))):continue
     w={j:typ for j,typ in obs.items() if j!=i}
     clear={x^56 for x in chess.scan_forward(chess.between(sq(i),sq(t))&0xffffffff)}
     key=(t,k,tuple(sorted(w.items())),tuple(sorted(set(empty)|{i}|clear)))
     data.setdefault(key,[]).append([pin,heavy,move,i])
  charge(base,[],None)
  # A single known exterior piece moves. Include every geometric
  # destination in ranks 1-4; other unknowns only reduce this set.
  for i,k in base.items():
   for m in b.generate_pseudo_legal_moves(from_mask=1<<sq(i),to_mask=0xffffffff):
    j=m.to_square^56
    assert j not in base
    obs=base.copy(); del obs[i];obs[j]=k
    empty=({i,33}|{x^56 for x in chess.scan_forward(chess.between(m.from_square,m.to_square)&0xffffffff)})-{j}
    charge(obs,empty,[i,j])
 return data

def partitions():
 return [dict(id=i,t=t,k=k,known=obs,empty=empty,provenance=v)
     for i,((t,k,obs,empty),v) in enumerate(sorted(cases().items()))]

def classify(out):
 from collections import defaultdict
 groups=defaultdict(list); prior={};exclude=[]
 for r in out:
  obs=tuple(map(tuple,r['known']));i=r['id']
  if r['t']==18:
   found=next((x for x in [40,*range(42,48)] if (x,R) in obs),None)
   if found is not None:prior[i]=f'KingWait-Qc6-R{found}.log';continue
  if r['t']==24 and (32,Q) in obs:prior[i]='KingWait-Ba5-32-4.log';continue
  if r['t']==24 and (41 in r['empty'] or (41,Q) in obs):
   assert 33 in r['empty'];exclude.append(i);continue
  groups[(r['t'],r['k'],obs)].append(r)
 grouped=[]
 for i,((t,k,known),rs) in enumerate(groups.items()):
  empty=sorted(set.intersection(*(set(r['empty']) for r in rs)))
  grouped.append(dict(id=i,t=t,k=k,known=known,empty=empty,ids=[r['id'] for r in rs]))
 return grouped,prior,exclude

def write(p,name,x):
 (p/(name+'.json')).write_text(json.dumps(x,indent=1)+'\n')
 (p/(name+'.txt')).write_text(''.join(' '.join(map(str,[r['id'],r['t'],r['k'],len(r['known']),len(r['empty']),*[i for n in r['known'] for i in n],*r['empty']]))+'\n' for r in x))

if __name__=='__main__':
 p=Path(sys.argv[1]) if len(sys.argv)>1 else here/'logs'
 p.mkdir(exist_ok=True,parents=True)
 out=partitions()
 g,prior,exclude=classify(out)
 write(p,'WaitPartitions',out);write(p,'WaitGrouped',g)
 from collections import Counter
 print(Counter((r['t'],r['k']) for r in out),'total',len(out),'grouped',len(g),'prior',len(prior),'excluded event',len(exclude))
