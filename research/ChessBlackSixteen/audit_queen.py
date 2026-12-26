"""Full early W5 Qxb7 prefix audit, independent of the C++ chess generator.

A history is counted only if ALL possible following White events have the
required handoff. Exact residual certificates may be shared only when
the EXACT input state of the conservative C++ observation solver coincides.
Unobserved pawn positions (other than the b-file) are deliberately absent.
OPEN rows never count.
"""
import importlib.util
from pathlib import Path
_spec=importlib.util.spec_from_file_location("sixteen_audit",Path(__file__).with_name("audit.py"))
_mod=importlib.util.module_from_spec(_spec);_spec.loader.exec_module(_mod)
globals().update({k:v for k,v in vars(_mod).items() if not k.startswith("_")})
def fromhist(h):
 b=chess.Board()
 for u in h:
  m=chess.Move.from_uci(u);assert b.is_legal(m);b.push(m)
 return b
def boardkey(b,d,q):
 return b.board_fen(),b.turn,b.castling_rights,b.ep_square,d,q
def solverkey(b,d,q):
 # Mirrors Home(p), White(w), Outside(v) in concrete_early.cpp.
 # Include turn/rights/ep as extra conservative equality checks.
 black=[];upper_w=[];outer=[];stock=Counter()
 for s,pc in b.piece_map().items():
  t=s^56;k=pc.piece_type-1
  if not pc.color:black.append((t,k))
  elif t<32:upper_w.append((t,k))
  else:
   if unit(k):stock[cls(k,t)]+=1
   if unit(k) or k==P and t%8==1:outer.append((t,k))
 return tuple(sorted(black)),tuple(sorted(upper_w)),tuple(sorted(outer)),tuple(sorted(stock.items())),b.turn,b.castling_rights,b.ep_square,d,q
def inputrow(b,d,q,i):
 mirror=lambda mask:sum(1<<(s^56) for s in chess.scan_forward(mask))
 rights=(1 if b.has_queenside_castling_rights(False) else 0)|(2 if b.has_kingside_castling_rights(False) else 0)|(4 if b.has_queenside_castling_rights(True) else 0)|(8 if b.has_kingside_castling_rights(True) else 0)
 nums=[mirror(b.occupied_co[c]) for c in (False,True)]+[mirror(b.pieces_mask(k,False)|b.pieces_mask(k,True)) for k in chess.PIECE_TYPES]
 return ' '.join(map(str,[i,d,q,*nums,-1 if b.ep_square is None else b.ep_square^56,rights]))
def exact_state(b,d,q):
 c=b.copy(stack=False);st=Counter();w=[];known=[]
 for s,pc in b.piece_map().items():
  t=s^56;k=pc.piece_type-1
  if pc.color:
   if t<32:w.append((t,k))
   else:
    c.remove_piece_at(s)
    if unit(k):st[cls(k,t)]+=1
    if unit(k) or k==P and t%8==1:known.append((t,k))
 return State(c,w,st,d,q),known
def queen():
 u=a.root_b7(Q)
 u.b.remove_piece_at(sq(11));put(u.b,3,Q,chess.BLACK)
 h0=u.after_black(1,9)
 h1=u.after_white(3,0,9,Q).after_black(1,17)
 h2=u.after_white(*inside(0,1,Q)).after_black(3,1)
 tbl0=phase(h0,'Early5-Q-handoff-0.log',[],ref=True)
 tbl1=phase(h1,'Early5-handoff-1.log',[],ref=True)
 tbl2=phase(h2,'Early5-Q-handoff-2.log',[ent(1,R)])
 assert h0.after_black(3,11).b.board_fen()==a.root_b7(Q).after_black(1,9).b.board_fen()
 assert h1.after_black(3,11).b.board_fen()==a.root_b7(Q).after_white(3,0,9,Q).after_black(1,17).b.board_fen()
 x=u.after_white(*inside(0,18,Q)).after_black(3,11)
 tbl3=phase(x,'Early5-Qxc6-Qd7.log',[inside(0,11,Q),ent(1,R),ent(19,N),ent(21,N)])
 y=x.after_white(*inside(0,11,Q)).after_black(20,11)
 tbl4=phase(y,'Early5-Qxd7-Bxd7.log',[ent(1,R)])
 listed={tuple(map(int,l[1:5])):(int(l[5]),l[6]) for l in rows('Early5-Qxb7.log') if l[0]=='group'}
 assert len(listed)==49
 assert {k for k,v in listed.items() if v[1]=='OPEN'}=={(0,-1,-1,3),(3,9,Q,3),(1,1,Q,2),(1,16,Q,3),(1,18,Q,2),(2,18,N,2),(2,18,B,2),(2,20,N,2),(2,21,N,2)}
 high=set()
 for op,t,k,q in [(1,16,4,3),(2,18,1,2),(2,20,1,2)]:
  l=rows(f'Early5-Q-{op}-{t}-{k}.log')
  assert len(l)==1 and l[0][:9]==['earlyQ',str(op),str(t),str(k),'4',str(q),'PASS','cuts','0']
  high.add((op,t,k,q))
 critical=[];counts=Counter();nextcounts=Counter();total=0
 plan=['b8c6','d7d6','c8e6','g8f6']
 def save(b,m,d,q):
  critical.append((d,q,[v.uci() for v in b.move_stack]+[m.uci()]))
 def walk(b,j=0):
  nonlocal total
  if j==4:
   for m in list(b.generate_legal_moves(to_mask=chess.BB_B7)):
    if b.piece_type_at(m.from_square)!=chess.QUEEN or not b.is_capture(m):continue
    b.push(m);total+=1;b.push_san('Rb8')
    for w in list(b.legal_moves):
     t,k=w.to_square^56,b.piece_type_at(w.from_square)-1
     q=3-int(b.is_capture(w))
     op=(1 if w.from_square==chess.B7 else 2) if w.to_square>=32 else (3 if w.from_square==chess.B7 else 0)
     key=(op,t if op in (1,2) else 9 if op==3 else -1,k if op else -1,q)
     counts[key]+=1;assert key in listed
     if listed[key][1]=='PASS' or key in high:continue
     if op in (0,3):
      b.push(w);b.push_san('Rxb7' if op==0 else 'Rb6');b.pop();b.pop()
      # The universal handoff tables have no remaining event.
      continue
     if op==2:
      assert (t,k) in {(18,B),(21,N)}
      save(b,w,4,2);continue
     assert op==1 and k==Q and t in (1,18)
     b.push(w);b.push_san('Qxb8' if t==1 else 'Qd7')
     direct=t==1;table=tbl2 if direct else tbl3
     for z in list(b.legal_moves):
      v,kz=z.to_square^56,b.piece_type_at(z.from_square)-1
      nextcounts['direct' if direct else 'Qc6']+=1
      zz=(inside(0,v,kz) if z.from_square==chess.C6 and not direct else ent(v,kz)) if z.to_square>=32 else (3,0,18,Q) if z.from_square==chess.C6 and not direct else wait()
      assert zz in table
      if table[zz][2]=='PASS':continue
      assert not direct
      if zz==inside(0,11,Q):
       b.push(z);b.push_san('Bxd7');nextcounts['Qd7']+=1
       for v2 in b.generate_legal_moves(to_mask=chess.BB_B8):
        assert b.piece_type_at(v2.from_square)!=chess.ROOK
       b.pop();b.pop()
      else:
       assert zz in [ent(19,N),ent(21,N)],zz
       save(b,z,3,1)
     b.pop();b.pop()
    b.pop();b.pop()
   return
  for m in list(b.generate_legal_moves(to_mask=0xffffffff)):
   b.push(m);v=chess.Move.from_uci(plan[j]);assert b.is_legal(v)
   b.push(v);walk(b,j+1);b.pop();b.pop()
 walk(chess.Board())
 assert total==4160 and counts==Counter({k:v[0] for k,v in listed.items()})
 assert nextcounts==Counter({'direct':95504,'Qc6':150530,'Qd7':4160})
 fixtures=json.loads((root/'early-queen-fixtures.json').read_text())
 assert len(critical)==45 and Counter((d,q,tuple(h)) for d,q,h in critical)==Counter((d,q,tuple(h)) for d,q,h in fixtures)
 states={}
 for i,(d,q,h) in enumerate(fixtures):
  b=fromhist(h);k=solverkey(b,d,q);states[i]=(b,d,q,h,k)
 assert len({boardkey(b,d,q) for b,d,q,h,k in states.values()})==10
 assert len({k for b,d,q,h,k in states.values()})==4
 results={}
 for l in rows('Early5-Q-concrete.log'):
  assert l[0]=='case'
  i,d,q=int(l[1]),int(l[2]),int(l[3]);b,d0,q0,h,k=states[i]
  assert (d,q)==(d0,q0) and l[4]=='exact'
  if l[6]!='PASS':continue
  f,t=map(int,l[7:9])
  assert b.is_legal(chess.Move(sq(f),sq(t)))
  s,v=exact_state(b,d,q)
  assert len(v)==int(l[5])
  safe_observed(s,v,f,t)
  results[k]=(i,f,t)
 for b,d,q,h,k in states.values():
  if k not in results:continue
  i,f,t=results[k];assert b.is_legal(chess.Move(sq(f),sq(t)))
  s,v=exact_state(b,d,q);safe_observed(s,v,f,t)
 open_roots={tuple(h[:9]) for b,d,q,h,k in states.values() if k not in results}
 closed=4160-len(open_roots)
 print('Early queen: 4160 first histories,',sum(counts.values()),'immediate second histories;',dict(nextcounts),'third histories; 45 exceptional histories with 10 full positions / 4 observation states')
 print('Certified observation states:',len(results),'/ 4; remaining distinct first histories:',len(open_roots))
 print('New early Qxb7 first histories:',closed,'/ 4160')
 print('W5 total:',78826+closed,'/ 82986; cumulative W3--W5:',80392+closed,'/ 85020')
 return closed
if __name__=='__main__':queen()
