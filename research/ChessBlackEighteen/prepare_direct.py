"""Conservative lower-source partition after direct Rxb8+ Qc8.
The putative upper events come from the complete generic table.
"""
from pathlib import Path
from collections import defaultdict,Counter
import json,sys
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent/'ChessBlackSeventeen'))
from audit_early import a,audit,P,N,B,R,Q,K,sq,cls,unit,chess

def cases(table):
 s=a.root_b7(R).after_white(*a.inside(0,1,R)).after_black(11,2)
 gaps=[]
 for l in Path(table).read_text().splitlines():
  r=l.split()
  if r and r[0]=='next' and r[7]=='OPEN' and r[1]!='0':gaps.append(tuple(map(int,r[1:5])))
 data={}
 for pin,heavy in ((B,R),(B,Q),(Q,R)):
  base={49:P,41:heavy,32:pin}
  b=s.b.copy(stack=False);b.turn=True
  for i,k in base.items():a.put(b,i,k)
  assert not b.piece_at(sq(33))
  def add(ev,obs,empty,source):
   key=(ev,tuple(sorted(obs.items())),tuple(sorted(empty)))
   data.setdefault(key,[]).append([pin,heavy,source])
  for op,j,t,k in gaps:
   ev=(op,j,t,k)
   if op==1:add(ev,base,{33},None);continue
   if op==3:
    src=s.w[j][0]
    for m in b.generate_pseudo_legal_moves(from_mask=1<<sq(src),to_mask=0xffffffff):
     i=m.to_square^56;assert i not in base
     obs=base.copy();obs[i]=k
     empty=({33}|{x^56 for x in chess.scan_forward(chess.between(m.from_square,m.to_square)&0xffffffff)})-{i}
     add(ev,obs,empty,i)
    continue
   assert op==2
   st=s.stock.copy()
   for i,typ in base.items():
    if unit(typ):st[cls(typ,i)]-=1
   for i in sorted(audit.sources(s,t,k)-{33}):
    if i in base and base[i]!=k:continue
    if i not in base and unit(k) and st[cls(k,i)]<=0:continue
    c=b.copy(stack=False);a.put(c,i,k)
    if not any(m.to_square==sq(t) for m in c.generate_pseudo_legal_moves(from_mask=1<<sq(i),to_mask=1<<sq(t))):continue
    obs=base.copy();obs.pop(i,None)
    empty={33,i}|{x^56 for x in chess.scan_forward(chess.between(sq(i),sq(t))&0xffffffff)}
    add(ev,obs,empty,i)
 return data

def group(data):
 groups=defaultdict(list)
 x=[]
 for i,((ev,known,empty),p) in enumerate(sorted(data.items())):
  row=dict(id=i,ev=ev,known=known,empty=empty,provenance=p);x.append(row);groups[(ev,known)].append(row)
 y=[]
 for i,((ev,known),rs) in enumerate(sorted(groups.items())):
  empty=sorted(set.intersection(*(set(r['empty']) for r in rs)))
  y.append(dict(id=i,ev=ev,known=known,empty=empty,ids=[r['id'] for r in rs]))
 return x,y

def write(p,name,x):
 (p/(name+'.json')).write_text(json.dumps(x,indent=1)+'\n')
 (p/(name+'.txt')).write_text(''.join(' '.join(map(str,[r['id'],*r['ev'],len(r['known']),len(r['empty']),*[i for n in r['known'] for i in n],*r['empty']]))+'\n' for r in x))

if __name__=='__main__':
 p=Path(sys.argv[1]) if len(sys.argv)>1 else here/'logs'
 data=cases(p/'Direct-Qc8.log');x,y=group(data)
 write(p,'DirectPartitions',x);write(p,'DirectGrouped',y)
 print(len(x),'source partitions,',len(y),'groups')
 for r in y:print(r['id'],r['ev'],r['known'],r['empty'],len(r['ids']))
