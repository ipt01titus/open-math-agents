"""Independent python-chess audit of the reported finite frontiers.

It checks move geometry, event coverage including the wait event, exact
opening histories and the first observed answer.  It does NOT re-prove
the recursive C++ subcertificates.
"""
from pathlib import Path
from collections import Counter
import importlib.util
import json
import chess
root=Path(__file__).resolve().parent
logs=root/'logs'
spec=importlib.util.spec_from_file_location('b7prior',root.parent/'ChessBlackFourteen/audit.py')
a=importlib.util.module_from_spec(spec);spec.loader.exec_module(a)
P,N,B,R,Q,K=a.P,a.N,a.B,a.R,a.Q,a.K
State,ent,inside,wait=a.State,a.ent,a.inside,a.wait
sq,put,cls,unit=a.sq,a.put,a.cls,a.unit
upper=chess.BB_ALL ^ 0xffffffff
checks=0

def rows(n):
 return [l.split() for l in (logs/n).read_text().splitlines() if l.strip()]
def phase(s,n,gaps,ref=False):
 data=rows(n)
 found={}
 for l in data:
  if l[0]!='next':continue
  op,j,t,k,d,q=map(int,l[1:7]);key=(op,j,t,k)
  assert key not in found
  found[key]=(d,q,l[7])
 required=s.events()
 if ref:required.pop(wait())
 assert set(required)<=set(found),(n,set(required)-set(found))
 assert all(found[key][:2]==v for key,v in required.items()),n
 assert {key for key,v in found.items() if v[2]=='OPEN'}==set(gaps),n
 last=[l for l in data if l[0]=='phase']
 assert len(last)==1 and last[0][1:5]==[str(len(found)),str(len(gaps)),'cuts','0'],n
 if ref:assert ['wait','REF'] in data
 print(n,'required',len(required),'listed',len(found),'open',len(gaps),'PASS coverage')
 return found

def safe_observed(s,observed,f,t,denied=frozenset()):
 global checks
 b=s.b.copy(stack=False);st=s.stock.copy()
 for i,k in observed:
  assert i>=32 and b.piece_at(sq(i)) is None
  put(b,i,k)
  if unit(k):st[cls(k,i)]-=1;assert st[cls(k,i)]>=0
 b.turn=chess.BLACK
 m=chess.Move(sq(f),sq(t))
 assert b.is_legal(m),(b.fen(),m.uci())
 assert not chess.between(m.from_square,m.to_square)&0xffffffff
 b.push(m);king=b.king(chess.BLACK)
 # The proof drops an exterior trader from the defending core. Audit
 # this stronger shell as well, so it needn't rely on the traded man.
 if t>=32:b.remove_piece_at(sq(t))
 assert not b.is_attacked_by(chess.WHITE,king)
 for i in range(32,64):
  if b.piece_at(sq(i)) is not None:continue
  for k in range(6):
   if k==P and i>=56 or unit(k) and not st[cls(k,i)] or (i,k) in denied:continue
   put(b,i,k)
   assert not b.is_attacked_by(chess.WHITE,king),(b.fen(),f,t,i,k)
   b.remove_piece_at(sq(i));checks+=1

def response(n,s,known,expected,denied=frozenset()):
 data=rows(n)
 r=[l for l in data if l[0]=='row']
 assert len(r)==1 and r[0][4]=='PASS' and tuple(map(int,r[0][5:7]))==expected
 assert any(l[:3]==['cover','1','0'] for l in data)
 assert all(l[3]=='0' for l in data if l[0]=='stats')
 safe_observed(s,known,*expected,denied)

def sources(s,t,k):
 b=s.b.copy(stack=False);b.turn=chess.WHITE
 ans=set()
 for i in range(32,64):
  if k==P and i>=56:continue
  put(b,i,k)
  if any(m.to_square==sq(t) for m in b.generate_pseudo_legal_moves(from_mask=1<<sq(i),to_mask=1<<sq(t))):ans.add(i)
  b.remove_piece_at(sq(i))
 return ans

def late():
 r=a.root_b7(R)
 # Exhaustion of the previous Qxc6 frontier (72 events, one open).
 x=r.after_white(*ent(18,Q)).after_black(1,9)
 a.phase('rQc6afterRb7.log',x,[ent(9,R)])
 y=x.after_white(*ent(9,R))
 a.phase('rQc6Rxb7Qxc6.log',y.after_black(11,18),[inside(0,1,R)])
 # Prior 14 of 16 bishop placements; only g4 and h3 were open.
 old=a.rows('rQc6Rxb7Rb8-B2.log')
 assert {int(l[2]) for l in old if l[0]=='row' and l[4]=='OPEN'}=={38,47}
 assert len([l for l in old if l[0]=='row' and l[4]=='PASS'])==14
 z=y.after_black(4,3)
 phase(z,'Qxc6-king-d8-All.log',[(3,1,9,R),ent(26,N)])
 for k in (38,47):
  for q in (33,41):
   s=z.after_white(3,1,9,R)
   response(f'Qxc6-retreat-B{k}-R{q}-All.log',s,[(q,R),(k,B),(49,P)],(21,38) if k==38 else (11,2))
  response(f'Qxc6-Nc5-B{k}-All.log',z.after_white(*ent(26,N)),[(k,B),(49,P)],(11,2))
 print('Qxc6: all earlier cases, both residual light bishops and both retreats covered')
 # Immediate Rxb8+, Nxb8. Six precisely identified immediate events.
 d=r.after_white(*inside(0,1,R)).after_black(18,1)
 missing=[ent(t,k) for t,k in [(1,R),(1,Q),(11,B),(11,Q),(19,N),(21,N)]]
 phase(d,'Direct-Nxb8-All.log',missing)
 assert sources(d,11,Q)==sources(d,11,B)=={32}
 assert sources(d,19,N)=={34,36}
 assert sources(d,21,N)=={36,38}
 assert sources(d,1,R)==sources(d,1,Q)=={33,41,49,57}
 pin=frozenset({(32,B),(32,Q)})
 for t,k,f,to in [(1,R,11,2),(1,Q,11,2),(11,B,20,11),(11,Q,20,11),(19,N,11,19),(21,N,12,21)]:
  for p in ([49] if t==1 else [49,41]):
   response(f'Direct-E{t}-{k}-P{p}-All.log',d.after_white(*ent(t,k)),[(p,P)],(f,to),pin)
 # If there is a pin on a4 but no lower heavy on b3, both remaining
 # immediate b8 events after the pawn recapture are geometrically excluded.
 for t,f in [(19,12),(21,14)]:
  v=d.after_white(*ent(t,N)).after_black(f,t)
  phase(v,'Direct-Nxd6-exd6-All.log' if t==19 else 'Direct-Nxf6-gxf6-All.log',[ent(1,R),ent(1,Q)])
  assert sources(v,1,R)==sources(v,1,Q)=={33,41,49,57}
 print('Direct: missing events imply simultaneous B/Q a4 and R/Q b3, with original b2-b3-b4 stack')
 # Earlier Kd8 and quiet Rb8 (not the same as the old charged Rxb8).
 for p in (0,1):
  base=State(a.old.setup(p));base.add(9,R)
  s=base.after_black(4,3).after_white(*inside(0,1,R)).after_black(2 if p else 0,1)
  assert s.d==4 and s.q==3
  phase(s,f'First-Kd8-Rb8-Rxb8-P{p}-All.log',[])
 print('Earlier Kd8, Rb8, Rxb8: both old phases pass, not an all-events initial strategy')

def board_input(history,id):
 b=chess.Board()
 for u in history:
  m=chess.Move.from_uci(u);assert b.is_legal(m);b.push(m)
 assert len(history)==13 and b.turn==chess.BLACK and b.piece_at(chess.C6)==chess.Piece(chess.QUEEN,True)
 mirror=lambda mask:sum(1<<(s^56) for s in chess.scan_forward(mask))
 rights=(1 if b.has_queenside_castling_rights(False) else 0)|(2 if b.has_kingside_castling_rights(False) else 0)|(4 if b.has_queenside_castling_rights(True) else 0)|(8 if b.has_kingside_castling_rights(True) else 0)
 nums=[mirror(b.occupied_co[c]) for c in (False,True)]+[mirror(b.pieces_mask(k,False)|b.pieces_mask(k,True)) for k in chess.PIECE_TYPES]
 return b,' '.join(map(str,[id,4,2,*nums,-1 if b.ep_square is None else b.ep_square^56,rights]))

def early():
 # The queen has not played Qd7 yet on White's fifth turn.
 u=a.root_b7(R)
 u.b.remove_piece_at(sq(11));put(u.b,3,Q,chess.BLACK)
 h0=u.after_black(1,9)
 h1=u.after_white(3,0,9,R).after_black(1,17)
 h2=u.after_white(*inside(0,1,R)).after_black(3,1)
 tbl0=phase(h0,'Early5-handoff-0.log',[ent(18,Q)],ref=True)
 tbl1=phase(h1,'Early5-handoff-1.log',[],ref=True)
 tbl2=phase(h2,'Early5-handoff-2.log',[ent(1,R),ent(1,Q),ent(18,Q),ent(21,N)])
 assert h0.after_black(3,11).b.board_fen()==a.root_b7(R).after_black(1,9).b.board_fen()
 assert h1.after_black(3,11).b.board_fen()==a.root_b7(R).after_white(3,0,9,R).after_black(1,17).b.board_fen()
 data=rows('Early5-Rxb7.log')
 listed={tuple(map(int,l[1:5])):(int(l[5]),l[6]) for l in data if l[0]=='group'}
 assert len(listed)==23
 assert {k for k,v in listed.items() if v[1]=='OPEN'}=={(0,-1,-1,3),(1,1,R,2),(3,9,R,3)}
 plan=['b8c6','d7d6','c8e6','g8f6']
 total=0;counts=Counter();critical=[];nextcounts=Counter()
 def walk(b,j=0):
  nonlocal total
  if j==4:
   for m in list(b.generate_legal_moves(to_mask=chess.BB_B7)):
    if b.piece_type_at(m.from_square)!=chess.ROOK or not b.is_capture(m):continue
    b.push(m);total+=1;b.push_san('Rb8')
    for w in list(b.legal_moves):
     t,k=w.to_square^56,b.piece_type_at(w.from_square)-1
     q=3-int(b.is_capture(w))
     op=(1 if w.from_square==chess.B7 else 2) if w.to_square>=32 else (3 if w.from_square==chess.B7 else 0)
     key=(op,t if op in (1,2) else 9 if op==3 else -1,k if op else -1,q)
     counts[key]+=1;assert key in listed
     if listed[key][1]=='PASS':continue
     b.push(w)
     mode=0 if op==0 else 1 if op==3 else 2
     b.push_san(['Rxb7','Rb6','Qxb8'][mode])
     tbl=[tbl0,tbl1,tbl2][mode]
     for z in list(b.legal_moves):
      t,k=z.to_square^56,b.piece_type_at(z.from_square)-1
      nextcounts[mode]+=1
      zz=ent(t,k) if z.to_square>=32 else wait()
      if zz==wait() and mode<2:
       # Exactly the previously certified handoff; Qd7 after any wait.
       b.push(z);assert b.is_legal(chess.Move.from_uci('d8d7'));b.pop()
       continue
      assert zz in tbl and tbl[zz][0]==(5 if mode<2 else 4)-int(z.to_square>=32)
      if tbl[zz][2]=='OPEN':
       assert mode==0 and zz==ent(18,Q)
       critical.append([m.uci() for m in b.move_stack]+[z.uci()])
     b.pop();b.pop()
    b.pop();b.pop()
   return
  for m in list(b.generate_legal_moves(to_mask=0xffffffff)):
   b.push(m);v=chess.Move.from_uci(plan[j]);assert b.is_legal(v)
   b.push(v);walk(b,j+1);b.pop();b.pop()
 walk(chess.Board())
 assert total==119 and counts==Counter({k:v[0] for k,v in listed.items()})
 assert nextcounts[0]==53853 and nextcounts[2]==2528
 fixtures=json.loads((root/'early-fixtures.json').read_text())
 assert len(critical)==10 and Counter(tuple(h) for h in critical)==Counter(tuple(h) for h in fixtures)
 con=rows('Early5-concrete.log')
 assert len(con)==10
 for i,h in enumerate(fixtures):
  b,raw=board_input(h,i)
  l=con[i];assert l[:10]==['case',str(i),'4','2','exact','6','PASS','3','11','cuts'] and l[10]=='0'
  assert b.is_legal(chess.Move.from_uci('d8d7'))
  # Audit the witnessed move under all unspecified lower pawns/kings.
  # All remaining non-pawn/non-king pieces plus the b-pawn are known.
  w=[];known=[];st=Counter()
  c=b.copy(stack=False)
  for s,pc in b.piece_map().items():
   t=s^56;k=pc.piece_type-1
   if pc.color:
    if t<32:w.append((t,k))
    else:
     c.remove_piece_at(s)
     if unit(k):st[cls(k,t)]+=1
     if unit(k) or k==P and t%8==1:known.append((t,k))
  safe_observed(State(c,w,st,4,2),known,3,11)
 print('Early fifth Rxb7:',total,'first histories;',sum(counts.values()),'immediate second histories;',dict(nextcounts),'third histories; all 10 exceptional Qxc6 histories PASS')
 print('New totals W5: 78826/82986; W3--W5: 80392/85020')

if __name__=='__main__':
 late()
 early()
 print('Independent conditional attack checks:',checks)
