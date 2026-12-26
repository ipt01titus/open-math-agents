"""Refinement after Bxc6 or Qxc6, ...Nd7 instead of Kd8."""
from prepare_c6 import *
def refine_nd7(p,typ):
 s=a.root_b7(R).after_white(*a.inside(0,1,R)).after_black(11,2).after_white(*a.ent(18,typ)).after_black(21,11)
 gaps=[tuple(map(int,l.split()[1:5])) for l in (p/f'C6alt-{typ}-21,11.log').read_text().splitlines() if l.startswith('next ') and l.split()[7]=='OPEN' and l.split()[1]!='0']
 data={}
 for (first,obs,empty),prov in cases(p/'Direct-Qc8.log').items():
  if first!=a.ent(18,typ):continue
  base=dict(obs);b=s.b.copy(stack=False);b.turn=True
  for i,k in base.items():a.put(b,i,k)
  def add(ev,known,empty,src):
   data.setdefault((ev,tuple(sorted(known.items())),tuple(sorted(empty))),[]).append([obs,prov,src])
  for ev in gaps:
   op,j,t,k=ev
   if op==1:add(ev,base,empty,None);continue
   if op==3:
    src=s.w[j][0]
    for m in b.generate_pseudo_legal_moves(from_mask=1<<sq(src),to_mask=0xffffffff):
     i=m.to_square^56
     assert i not in base
     known=base.copy();known[i]=k
     vac=(set(empty)|{x^56 for x in chess.scan_forward(chess.between(m.from_square,m.to_square)&0xffffffff)})-{i}
     add(ev,known,vac,i)
    continue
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
  x,y=group(refine_nd7(p,k))
  write(p,f'C6-{k}-Nd7-Partitions',x);write(p,f'C6-{k}-Nd7-Grouped',y)
  print(k,len(x),len(y))
