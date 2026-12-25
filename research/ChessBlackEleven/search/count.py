"""Independent prefix enumeration with python-chess. Run from ChessBlackEleven."""
import chess
from collections import Counter
from pathlib import Path
lines=Path("../ChessBlackTen/logs/remaining.log").read_text().splitlines()
board=chess.Board()
plan=['b8c6','d7d6','c8e6','g8f6','d8d7']
groups=Counter()
roots=Counter()
seconds=Counter()
w=Counter()
gone=Counter()
supplied=set()
reused=Counter()
special=Counter()
lower=Counter()
other=Counter()
six=Counter()
def fifth(t):
 k=board.piece_type_at(t^56)
 assert k and k!=chess.KING
 for m in list(board.generate_legal_moves()):
    if m.to_square>=32:
      s=m.to_square^56
      if s in ({8,9,13,14,15,17,20,21} if t==31 else {9,20}):
        special[t,s]+=1
      else:
        if t==31:
          assert s in {30,29,28,27,26,25,23,22,19,18,16,24},s
          if s in (16,24):assert not board.is_capture(m)
        other[t]+=1
    else:
      lower[t]+=1
      board.push(m)
      board.push_uci(plan[4])
      if t==31 and m.from_square!=chess.H5 and k in (chess.BISHOP,chess.QUEEN):
        for x in board.generate_legal_moves(to_mask=chess.BB_E6):
          if board.piece_type_at(x.from_square) in (chess.KNIGHT,chess.ROOK):
            board.push(x)
            board.push_uci('d7e6')
            board.pop();board.pop()
            six[t]+=1
      board.pop();board.pop()
def step(n,t,j):
 for m in list(board.generate_legal_moves()):
    if m.to_square>=32:
      s=m.to_square^56
      groups[n,t,j,s]+=1;seconds[n,t,j]+=1
      if j==3:
        hit=board.is_capture(m)
        board.push(m)
        key=board.fen(en_passant='fen').rsplit(' ',2)[0],hit
        board.pop()
        if n==3:supplied.add(key)
        elif key in supplied:reused[t]+=1
    else:
      w[n,t,j]+=1
      board.push(m)
      board.push_uci(plan[j])
      if not board.piece_at(t^56):gone[n,t,j]+=1
      if j<3:step(n,t,j+1)
      elif t in (27,28,29,31) and board.piece_at(t^56):fifth(t)
      board.pop();board.pop()
assert len(set(lines))==len(lines)==815
for l in sorted(lines,key=len,reverse=True):
 m=l.split()
 n=(len(m)+1)//2
 t=chess.parse_square(m[-1][2:])^56
 board.reset()
 for i,z in enumerate(m):
    move=board.parse_uci(z)
    if i%2:assert z==plan[i//2]
    else:assert (move.to_square>=32)==(i==len(m)-1) and not board.is_capture(move)
    board.push(move)
 board.push_uci(plan[n-1])
 roots[n,t]+=1
 step(n,t,n)
for t in (27,28,29,31):
 info=[t]+[v for n in (2,3) for v in (roots[n,t],w[n,t,3],gone[n,t,3])]+[lower[t],other[t],six[t]]
 expected=[' '.join(map(str,info))]+[f'{t} {s} {special[t,s]}' for s in range(32) if special[t,s]]+[f'{t} PASS']
 assert Path(f'logs/c{t}.log').read_text().splitlines()==expected,expected
 print('carry',*info, 'exact 5',sum(special[t,s] for s in range(32)))
for n,t in sorted(roots):
 for j in range(n,4):
    print(n,t,j,roots[n,t],seconds[n,t,j],w[n,t,j],gone[n,t,j])
print('roots',sum(roots.values()),'second',sum(seconds.values()),'lower',sum(w.values()),'exact5',sum(special.values()),'exact6',sum(six.values()))
print("Matched fourth-move positions", *(reused[t] for t in (27,28,31)), flush=True)
def line(n,t,j,lo=0,hi=32,old=False):
 hits=sum(groups[n,t,j,s] for s in range(lo,hi))
 body=f'{roots[n,t]} second {hits} waits {w[n,t,j]} of which departures {gone[n,t,j]}'
 if old:return f'{lo} {hi} {t} Be6 {body} Nf6 PASS'
 return f'{n} {j} {lo} {hi} {t} first {body} PASS'
def check(name,rows):
 actual=Path('logs',name+'.log').read_text().splitlines()
 assert rows==actual,(name,rows,actual)
for t,bounds in [(24,[0,32]),(25,[0,31,32]),(26,[0,32]),(30,[0,20,21,22,23,31,32])]:
 for lo,hi in zip(bounds,bounds[1:]):
    deep=t in (24,26) or lo in (20,22,31)
    check(('d' if deep else '')+f'{t}-{lo}-{hi}',[line(3,t,3,lo,hi,True)])
for t in (27,28,29,31):check(f'i{t}',[line(3,t,3)])
targets=[16,25,31,24,26,29,23,27,28,30]
assert set(roots)=={(2,t) for t in targets}|{(3,t) for t in range(24,32)}
check('pair',[line(2,t,2,0,28 if t==31 else 32) for t in (16,25,31,23)])
for t in (24,26,27,28,29,30):check(f't{t}',[line(2,t,2,0,31 if t==28 else 32)])
check('q31',[line(2,31,2,29,32)])
assert groups[2,31,2,28]==3 and groups[2,28,2,31]==1
check('queen',['h5 Qe5 2 PASS'])
check('duo',['31 e7e6 4/3 PASS','28 e7e6 4/3 PASS'])
for t in targets:
 rows=[line(2,t,3)]
 if t in (27,28,31):rows.append(f'transpositions {reused[t]}')
 check(f'w{t}',rows)
print('All intervals and all opening counts agree.')
