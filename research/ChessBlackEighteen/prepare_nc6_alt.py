"""Alternative development order only at four actual W4 prefixes
of W3 Nxc6. Verify all W6 transpositions against the former plan."""
from pathlib import Path
import sys,json
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent/'ChessBlackSeventeen'))
from audit_early import chess,components,UP,generic_key
from collections import Counter
prefix='g1f3 b8c6 f3d4 d7d6 d4c6 b7c6'.split()
chosen=('d2d4','h2h4','e2e3','e2e4')
def cases():
 b=chess.Board()
 for u in prefix:b.push_uci(u)
 cases=[];quiet=0;later=0;laterquiet=0
 for u in chosen:
  boards=[]
  for first,second in [('c8e6','g8f6'),('g8f6','c8e6')]:
   v=b.copy();v.push_uci(u);v.push_uci(first);boards.append((v,second))
  old,new=[q[0] for q in boards]
  quietsets=[]
  for v,second in boards:
   ss={}
   for m in v.generate_legal_moves(to_mask=0xffffffff):
    v.push(m);r=chess.Move.from_uci(second);assert v.is_legal(r);v.push(r)
    ss[m.uci()]=tuple(components(v));v.pop();v.pop()
   quietsets.append(ss)
  assert quietsets[0]==quietsets[1],(u,'different quiet W5')
  quiet+=len(quietsets[0])
  for m in old.generate_legal_moves(to_mask=0xffffffff):
   old.push(m);old.push_uci(boards[0][1])
   later+=len(list(old.generate_legal_moves(to_mask=UP)))
   laterquiet+=len(list(old.generate_legal_moves(to_mask=0xffffffff)))
   old.pop();old.pop()
  for m in list(new.generate_legal_moves(to_mask=UP)):
   t=m.to_square^56;k=new.piece_type_at(m.from_square)-1;q=3-int(new.is_capture(m));new.push(m)
   cases.append(dict(id=len(cases),history=prefix+[u,'g8f6',m.uci()],row=[5,t,k,0,4,q,*components(new)]))
   new.pop()
 return cases,quiet,later,laterquiet
if __name__=='__main__':
 p=Path(sys.argv[1]) if len(sys.argv)>1 else here/'logs'
 x,q,l,lq=cases()
 print('W5 alternative',len(x),'quiet transpositions',q,'W6 upper',l,'lower',lq)
 (p/'Nc6AltCases.json').write_text(json.dumps(x,indent=1)+'\n')
 seen={}
 for r in x:seen.setdefault(generic_key(tuple(r['row'])),r)
 (p/'Nc6AltInput.txt').write_text(''.join(' '.join(map(str,[r['id'],*r['row']]))+'\n' for r in seen.values()))
 print('generic groups',len(seen))
