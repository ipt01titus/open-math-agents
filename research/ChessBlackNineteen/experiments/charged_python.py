"""Independent exact python-chess replay for sampled pre-Qc8 positions.
White's legal upper moves and at most W additional lower moves; all
Black replies. Its proof of SAFE ignores all draws, so is conservative.
No claim is made beyond the specified budgets or these positions.
"""
import chess,sys,json,time
from pathlib import Path
root=Path(__file__).resolve().parent.parent

def solve(b,d,n,w,cap=10000000):
 seen={};visits=0
 def win(d,n,w):
  nonlocal visits
  visits+=1
  if visits>cap:raise TimeoutError('node cap')
  if d==0:return b.turn==False and b.is_checkmate()
  key=(b.pawns,b.knights,b.bishops,b.rooks,b.queens,b.kings,b.occupied_co[0],b.occupied_co[1],b.turn,b.castling_rights,b.ep_square,d,n,w)
  if key in seen:return seen[key]
  if b.turn:
   ms=[(m,m.to_square>=32,int(b.is_capture(m) and m.to_square>=32)) for m in b.legal_moves if (m.to_square>=32 or w) and (m.to_square<32 or n or not b.is_capture(m))]
   ms.sort(key=lambda t:(b.gives_check(t[0]),t[2]),reverse=True)
   res=False
   for m,c,q in ms:
    b.push(m);ok=win(d-c,n-q,w-(not c));b.pop()
    if ok:res=True;break
  else:
   ms=list(b.legal_moves)
   if not ms:res=b.is_check()
   else:
    ms.sort(key=lambda m:(b.is_capture(m),b.piece_type_at(m.from_square)==chess.KING),reverse=True)
    res=True
    for m in ms:
     b.push(m);ok=win(d,n,w);b.pop()
     if not ok:res=False;break
  if len(seen)>1500000:seen.clear()
  seen[key]=res
  return res
 return win(d,n,w),visits
if __name__=='__main__':
 data=json.load(open(root/'logs/ForcedMateTrees.json'));data+= [json.load(open(root/'logs/ShortMate.json'))]
 w=int(sys.argv[1]);ids=set(map(int,sys.argv[2:]))
 for r in data:
  if ids and r['id'] not in ids:continue
  b=chess.Board()
  for u in r['history'][:-2]:b.push_uci(u)
  assert b.turn==False and b.is_check() and b.is_legal(chess.Move.from_uci('c6d8'));b.push_uci('c6d8')
  t=time.monotonic()
  try:
   res,n=solve(b,4,2,w)
   print('case',r['id'],'waits',w,'WIN' if res else 'SAFE','visits',n,'seconds',round(time.monotonic()-t,2),flush=True)
  except TimeoutError:print('case',r['id'],'waits',w,'UNKNOWN',flush=True)
