"""Refinement after immediate Bxc6 or Qxc6 followed by Kd8.
No uncharged White move between the two arrivals audited below."""
from prepare_direct import cases,group,write
from prepare_wait import here,a,audit,P,N,B,R,Q,K,sq,cls,unit,chess
import json,sys
from pathlib import Path
def refine(p,typ):
 s=a.root_b7(R).after_white(*a.inside(0,1,R)).after_black(11,2).after_white(*a.ent(18,typ)).after_black(4,3)
 gaps=[tuple(map(int,l.split()[1:5])) for l in (p/f'Direct-c6-{typ}-Kd8.log').read_text().splitlines() if l.startswith('next ') and l.split()[7]=='OPEN' and l.split()[1]!='0']
 data={}
 base_cases=cases(p/'Direct-Qc8.log')
 for (first,obs,empty),prov in base_cases.items():
  if first!=a.ent(18,typ):continue
  base=dict(obs);b=s.b.copy(stack=False);b.turn=True
  for i,k in base.items():a.put(b,i,k)
  def add(ev,known,empty,src):
   data.setdefault((ev,tuple(sorted(known.items())),tuple(sorted(empty))),[]).append([obs,prov,src])
  for ev in gaps:
   op,j,t,k=ev
   if op==1:add(ev,base,empty,None);continue
   assert op==2
   st=s.stock.copy()
   for i,typ0 in base.items():
    if unit(typ0):st[cls(typ0,i)]-=1
   for i in sorted(audit.sources(s,t,k)-set(empty)):
    if i in base and base[i]!=k:continue
    if i not in base and unit(k) and st[cls(k,i)]<=0:continue
    c=b.copy(stack=False);a.put(c,i,k)
    if not any(m.to_square==sq(t) for m in c.generate_pseudo_legal_moves(from_mask=1<<sq(i),to_mask=1<<sq(t))):continue
    known=base.copy();known.pop(i,None)
    vac=set(empty)|{i}|{x^56 for x in chess.scan_forward(chess.between(sq(i),sq(t))&0xffffffff)}
    add(ev,known,vac,i)
 return data
if __name__=='__main__':
 p=Path(sys.argv[1]) if len(sys.argv)>1 else here/'logs'
 for k in (B,Q):
  x,y=group(refine(p,k))
  write(p,f'C6-{k}-Partitions',x);write(p,f'C6-{k}-Grouped',y)
  print(k,len(x),len(y))
