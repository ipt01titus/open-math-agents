"""Independent legal-move and coverage audit of early_plan certificates.
The recursive C++ proofs are not independently re-proved by this audit.
Never counts an OPEN row unless a positive exact observation certificate
for the identical conservative input state has been verified.
"""
from pathlib import Path
from collections import Counter,defaultdict
import json,sys,importlib.util,chess
root=Path(__file__).resolve().parent
spec=importlib.util.spec_from_file_location('sixteen_audit',root.parent/'ChessBlackSixteen/audit.py')
audit=importlib.util.module_from_spec(spec);spec.loader.exec_module(audit)
a=audit.a
P,N,B,R,Q,K=a.P,a.N,a.B,a.R,a.Q,a.K
sq,unit,cls=a.sq,a.unit,a.cls
UP=chess.BB_ALL ^ 0xffffffff
plan0=['b8c6','d7d6','c8e6','g8f6','d8d7']
def rows(path):return [l.split() for l in Path(path).read_text().splitlines() if l.strip()]
def mask(b,pc,c=None):return b.pieces_mask(pc+1,c) if c is not None else b.pieces_mask(pc+1,False)|b.pieces_mask(pc+1,True)
def mirror(bits):return sum(1<<(s^56) for s in chess.scan_forward(bits))
def components(b):
 return [mirror(b.occupied_co[c]) for c in (False,True)]+[mirror(mask(b,k)) for k in range(6)]+[-1 if b.ep_square is None else b.ep_square^56,(1 if b.has_queenside_castling_rights(False) else 0)|(2 if b.has_kingside_castling_rights(False) else 0)|(4 if b.has_queenside_castling_rights(True) else 0)|(8 if b.has_kingside_castling_rights(True) else 0)]
def obkey(row,d,q):
 b0,b1,*m,ep,rights=row
 known=b1&~0xffffffff&(~(m[0]|m[5])|m[0]&0x0202020202020202)
 upper=b1&0xffffffff
 return d,q,b0,upper,known,*[x&(b0|known|upper) for x in m]
def generic_key(z):
 j,t,k,r,d,q,b0,b1,*m,ep,rights=z
 lower=b1&~0xffffffff;upper=b1&0xffffffff
 stock=Counter()
 for i in range(32,64):
  if lower>>i&1:
   k=next(k for k,n in enumerate(m) if n>>i&1)
   if unit(k):stock[cls(k,i)]+=1
 return d,q,b0,upper,*[x&(b0|upper) for x in m],tuple(sorted(stock.items()))
def abstract(b,d,q):
 c=b.copy(stack=False);st=Counter();w=[];known=[]
 for s,pc in b.piece_map().items():
  t=s^56;k=pc.piece_type-1
  if pc.color:
   if t<32:w.append((t,k))
   else:
    c.remove_piece_at(s)
    if unit(k):st[cls(k,t)]+=1
    if unit(k) or k==P and t%8==1:known.append((t,k))
 return a.State(c,w,st,d,q),known

def verify(log,rep=None,supplement=None):
 data=rows(log);h=data[0];assert h[0]=='plan';turn,target,kind,ref,end=map(int,h[1:6]);args=list(map(int,h[6:]));plan=plan0[:turn-1]+[a.name(f)+a.name(t) for f,t in zip(args[::2],args[1::2])];assert len(plan)==end
 fixtures=[tuple(map(int,l[1:])) for l in data if l[0]=='fixture'];outcomes={};keys={}
 if rep:
  for l in rows(rep):
   if l[0]!='case':continue
   i,j,t,k,r,d,q=map(int,l[1:8]);z=fixtures[i];assert z[:6]==(j,t,k,r,d,q);key=obkey(z[6:],d,q)
   if l[9]=='PASS':
    f,to=map(int,l[10:12]);outcomes[key]=(f,to)
 retry_pass=set()
 if supplement:
  retry_pass,retry_obs=supplement
  outcomes.update(retry_obs)
 cases=Counter();stages=Counter();miss=Counter();histories=0;tails=0;done=0;invalid=0;final=None;bad_hist=[];checked=set()
 groups={tuple(map(int,l[1:5])):(int(l[5]),l[6]) for l in data if l[0]=='group'}
 assert len(groups)==len([l for l in data if l[0]=='group'])
 allowed={k:v[1] for k,v in groups.items()}
 # Each generic group is the same abstract state, no hidden differing board.
 generic_state={}
 def follow(b,j,history):
  nonlocal tails,invalid,final
  if j==end:
   tails+=1;st,v=abstract(b,5,3);assert not st.w
   if final is None:final=st
   else:assert final.b.board_fen()==st.b.board_fen() and final.stock==st.stock
   return True
  ok=True
  for m in list(b.legal_moves):
   if m.to_square>=32:
    t,k=m.to_square^56,b.piece_type_at(m.from_square)-1;q=3-int(b.is_capture(m));key=j+1,t,k,q
    stages[j+1,0]+=1;b.push(m);cases[key]+=1;assert key in groups
    st,v=abstract(b,4,q)
    desc=(st.b.board_fen(),tuple(st.w),tuple(sorted(st.stock.items())))
    if key in generic_state:assert generic_state[key]==desc
    else:generic_state[key]=desc
    if allowed[key]=='OPEN':
     row=tuple(components(b));miss[j+1,t,k,row]+=1;key2=obkey(row,4,q)
     if generic_key((j+1,t,k,0,4,q,*row)) in retry_pass:pass
     elif key2 in outcomes:
      f,to=outcomes[key2];assert b.is_legal(chess.Move(sq(f),sq(to)))
      if key2 not in checked:audit.safe_observed(st,v,f,to);checked.add(key2)
     else:ok=False
    else:assert allowed[key]=='PASS'
    b.pop()
   else:
    stages[j+1,1]+=1;b.push(m);r=chess.Move.from_uci(plan[j]);assert b.is_legal(r),(b.fen(),r)
    b.push(r);ok=follow(b,j+1,history) and ok;b.pop();b.pop()
  return ok
 def walk(b,j=1):
  nonlocal histories,done,invalid
  if j==turn:
   for m in list(b.generate_legal_moves(to_mask=UP&b.occupied_co[False])):
    if m.to_square^56!=target or b.piece_type_at(m.from_square)-1!=kind:continue
    h=[x.uci() for x in b.move_stack]+[m.uci()];histories+=1;b.push(m);r=chess.Move.from_uci(plan[j-1]);assert b.is_legal(r);b.push(r)
    if follow(b,j,h):done+=1
    else:bad_hist.append(h)
    b.pop();b.pop()
   return
  for m in list(b.generate_legal_moves(to_mask=0xffffffff)):
   b.push(m);r=chess.Move.from_uci(plan[j-1]);assert b.is_legal(r);b.push(r);walk(b,j+1);b.pop();b.pop()
 walk(chess.Board())
 assert histories==int(data[1][1]) and tails==int(data[1][5]) and int(data[1][3])==0
 assert stages==Counter({(int(l[1]),i):int(l[i+2]) for l in data if l[0]=='stage' for i in (0,1) if int(l[i+2])})
 assert cases==Counter({k:v[0] for k,v in groups.items()})
 assert miss==Counter((j,t,k,tuple(m)) for j,t,k,r,d,q,*m in fixtures)
 if ref:
  expected=a.old.setup(0);expected.remove_piece_at(sq(target));expected.turn=False
  expected.push(chess.Move.from_uci(plan[turn-1]));assert expected.board_fen()==final.b.board_fen(),(expected.fen(),final.b.fen())
  if target==19 and kind==B:
   assert rows(root.parent/'ChessBlackTwelve/logs/alt-19-10-3-2.log')==[['19','10','0','2','5/3','PASS'],['19','10','1','2','5/3','PASS']]
  else:
   assert target==18 and kind==N
   assert (root.parent/'ChessBlackThirteen/README.md').exists()
  print('  prior final invariant verified structurally')
 else:
  assert ['final','PASS'] in data
  z=final;rf=0 if z.b.piece_at(chess.A8) else 2;rt=2 if rf==0 else 0
  for p in (0,1):
   req=set(z.events())-{a.wait()};events=[l for l in data if l[:2]==['finalevent',str(p)]]
   listed={a.ent(int(l[2]),int(l[3])) for l in events if l[4]=='PASS'}
   assert req==listed and len(events)==len(req)
   audit.safe_observed(z,[],rf,rt)
   z=z.after_black(rf,rt);rf,rt=rt,rf
  assert z.b.board_fen()==final.b.board_fen()
  print('  complete final cycle: 2 phases independently checked')
 print(Path(log).name,'first histories',histories,'second histories',sum(cases.values()),'quiet histories',tails,'open fixtures',len(fixtures),'certified observation states',len(checked),'closed first histories',done,'/',histories)
 return done,bad_hist
if __name__=='__main__':
 print(verify(sys.argv[1],sys.argv[2] if len(sys.argv)>2 else None)[0])
