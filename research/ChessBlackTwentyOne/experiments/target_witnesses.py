"""Generate and independently verify full mate trees using python-chess.
They disprove universality of a particular Nd8 reply to the b7 stack,
not H2. The search omits draws conservatively for SAFE; every winning
tree and its full history is separately replayed with draw checks.
"""
from pathlib import Path
import chess,json,sys
root=Path(__file__).resolve().parents[1]/'logs/targets'
samples={r['id']:r for f in root.glob('samples-*.json') for r in json.loads(f.read_text())}
def board(r):
 b=chess.Board()
 for u in r['history']:b.push_uci(u)
 assert b.fen()==r['fen']
 return b
def generate(b,d,q,w):
 losses=set()
 def find(d,q,w):
  if not d:return {} if b.is_checkmate() and not b.turn else None
  k=(b._transposition_key(),d,q,w)
  if k in losses:return None
  if b.turn:
   ms=[m for m in b.legal_moves if (m.to_square>=32 or w) and (m.to_square<32 or q or not b.is_capture(m))]
   ms.sort(key=lambda m:(b.gives_check(m),b.is_capture(m)),reverse=True)
   for m in ms:
    l=int(m.to_square>=32);c=l*int(b.is_capture(m))
    b.push(m);z=find(d-l,q-c,w-(1-l));b.pop()
    if z is not None:return {m.uci():z}
  else:
   ms=list(b.legal_moves)
   if not ms:return {} if b.is_checkmate() else None
   ms.sort(key=lambda m:(b.is_capture(m),b.piece_type_at(m.from_square)==chess.KING),reverse=True)
   t={}
   for m in ms:
    b.push(m);z=find(d,q,w);b.pop()
    if z is None:break
    t[m.uci()]=z
   else:return t
  losses.add(k)
  return None
 return find(d,q,w)
def verify(r,t,w):
 b=chess.Board();d=q=0
 h=r['history']
 assert h[1:10:2]==['b8c6','d7d6','c8e6','g8f6','d8d7']
 assert h[-5:] in [['b4b7','a8b8','b7b8','c6d8',r['event']],['b4b7','c8b8','b7b8','c6d8',r['event']]]
 assert all(u in ['a8c8','c8a8'] for u in h[11:-5:2])
 for u in h:
  assert not b.is_game_over(claim_draw=False)
  if not b.turn:assert not b.can_claim_draw()
  m=chess.Move.from_uci(u);assert b.is_legal(m)
  if b.turn and m.to_square>=32:d+=1;q+=b.is_capture(m)
  b.push(m)
 assert b.fen()==r['fen'] and d+r['d']==6 and q+r['q']==4
 leaves=[];nodes=0
 def walk(t,d,q,k):
  nonlocal nodes
  nodes+=1
  assert d<=6 and q<=4 and k<=w and b.is_valid()
  if not t:
   assert not b.turn and b.is_checkmate()
   leaves.append((d,q,k));return
  assert not b.is_game_over(claim_draw=False)
  legal={m.uci():m for m in b.legal_moves}
  if b.turn:assert len(t)==1 and set(t)<=set(legal)
  else:assert set(t)==set(legal) and not b.can_claim_draw()
  for u,z in t.items():
   m=legal[u];l=int(b.turn and m.to_square>=32);c=l*int(b.is_capture(m));a=int(b.turn and not l)
   b.push(m);walk(z,d+l,q+c,k+a);b.pop()
 walk(t,d,q,0)
 return dict(nodes=nodes,leaves=len(leaves),max_landings=max(x[0] for x in leaves),max_captures=max(x[1] for x in leaves),max_waits=max(x[2] for x in leaves))
if __name__=='__main__':
 if len(sys.argv)>1 and sys.argv[1]=='generate':
  for arg in sys.argv[2:]:
   i,w=map(int,arg.split(':'));r=samples[i]
   t=generate(board(r),r['d'],r['q'],w)
   assert t is not None,(i,w)
   info=verify(r,t,w)
   (root/f'witness-{i:03}-{w}.json').write_text(json.dumps(dict(id=i,w=w,tree=t,summary=info),separators=(',',':'))+'\n')
   print('PASS',i,w,info,flush=True)
 else:
  certificates=[a for f in sorted(root.glob('witnesses-*.json')) for a in json.loads(f.read_text())]
  certificates += [json.loads(f.read_text()) for f in sorted(root.glob('witness-*.json'))]
  seen=set()
  for a in certificates:
   assert a['id'] not in seen;seen.add(a['id'])
   info=verify(samples[a['id']],a['tree'],a['w'])
   assert info==a['summary']
   print('PASS',a['id'],a['w'],info,flush=True)
  expected={int(l.split()[1]) for l in (root/'w1.log').read_text().splitlines() if ' WIN ' in l}
  assert seen==expected
