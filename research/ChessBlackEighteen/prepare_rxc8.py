"""Refine the two Qg4/Qh3 residuals of the immediate Rxc8 event."""
from prepare_direct import group,write
from prepare_wait import here,a,audit,P,N,B,R,Q,K,sq,cls,unit,chess
import sys
from pathlib import Path
def basecases():
 for q in (38,47):yield {32:B,41:R,49:P,q:Q}

def direct(table,wait=False):
 s=a.root_b7(R).after_white(*a.inside(0,1,R)).after_black(11,2).after_white(*a.inside(0,2,R)).after_black(4,11)
 if wait:
  s=s.after_black(11,2);gaps=[a.ent(18,N)]
 else:gaps=[tuple(map(int,l.split()[1:5])) for l in Path(table).read_text().splitlines() if l.startswith('next ') and l.split()[7]=='OPEN' and l.split()[1]!='0']
 data={}
 def charge(base,empty,prov):
  b=s.b.copy(stack=False);b.turn=True
  for i,k in base.items():a.put(b,i,k)
  def add(ev,known,empty,src):
   data.setdefault((ev,tuple(sorted(known.items())),tuple(sorted(empty))),[]).append([*prov,src])
  for ev in gaps:
   op,j,t,k=ev
   if op==1:add(ev,base,empty,None);continue
   assert op==2
   st=s.stock.copy()
   for i,typ in base.items():
    if unit(typ):st[cls(typ,i)]-=1
   for i in sorted(audit.sources(s,t,k)-set(empty)):
    if i in base and base[i]!=k:continue
    if i not in base and unit(k) and st[cls(k,i)]<=0:continue
    c=b.copy(stack=False);a.put(c,i,k)
    if not any(m.to_square==sq(t) for m in c.generate_pseudo_legal_moves(from_mask=1<<sq(i),to_mask=1<<sq(t))):continue
    obs=base.copy();obs.pop(i,None)
    vac=set(empty)|{i}|{x^56 for x in chess.scan_forward(chess.between(sq(i),sq(t))&0xffffffff)}
    add(ev,obs,vac,i)
 for base in basecases():
  q=next(i for i,k in base.items() if k==Q)
  if not wait:charge(base,{33},[q,None]);continue
  # The single uncharged White move after Kd7 may change any lower
  # piece, but only one known one. Use the same lower ray geometry
  # on the after-Kxc8 shell; no black man is below rank five.
  charge(base,set(),[q,None])
  b=s.b.copy(stack=False);b.turn=True
  for i,k in base.items():a.put(b,i,k)
  for i,k in base.items():
   for m in b.generate_pseudo_legal_moves(from_mask=1<<sq(i),to_mask=0xffffffff):
    j=m.to_square^56;assert j not in base
    obs=base.copy(); del obs[i];obs[j]=k
    empty=({i,33}|{x^56 for x in chess.scan_forward(chess.between(m.from_square,m.to_square)&0xffffffff)})-{j}
    charge(obs,empty,[q,[i,j]])
 return data
if __name__=='__main__':
 p=Path(sys.argv[1]) if len(sys.argv)>1 else here/'logs'
 for name,wait in [('Rxc8Direct',False),('Rxc8Wait',True)]:
  x,y=group(direct(p/'Direct-Rxc8-Kd7.log',wait))
  write(p,name,x);write(p,name+'Grouped',y)
  print(name,len(x),'partitions',len(y),'groups')
