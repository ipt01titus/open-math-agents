"""Third-turn quiet first landings on b6, e6, f6, g6 and d7, and all setup turns."""
from pathlib import Path
from collections import Counter
import chess
b=chess.Board()
setup=['b8c6','d7d6']
recaptures={chess.D7:('c8d7','d7e6'),chess.E6:('c8e6','g8f6'),chess.F6:('g8f6','c8e6'),
            chess.B6:('c7b6','c8e6'),chess.G6:('h7g6','c8e6')}
first,second,waits=Counter(),Counter(),Counter()
def follow(key,moves):
    for m in list(b.generate_legal_moves()):
        if m.to_square>=32:
            second[key]+=1
        else:
            waits[key]+=1
            b.push(m)
            b.push_uci(moves[0])
            if len(moves)>1:follow(key,moves[1:])
            b.pop()
            b.pop()
def scan(j):
    for m in list(b.generate_legal_moves()):
        if j<2:
            if m.to_square>=32:continue
            b.push(m)
            b.push_uci(setup[j])
            scan(j+1)
            b.pop()
            b.pop()
            continue
        if m.to_square not in recaptures:continue
        assert not b.is_capture(m)
        key=m.to_square^56,b.piece_type_at(m.from_square)-1
        first[key]+=1
        take,wait=recaptures[m.to_square]
        b.push(m)
        b.push_uci(take)
        follow(key,[wait,'g8f6','d8d7'] if key[0]==11 else [wait,'d8d7' if key[0] in (20,21) else 'g8f6'])
        b.pop()
        b.pop()
scan(0)
for k in sorted(first):print(*k,first[k],second[k],waits[k])
for c in [first,second,waits]:print(sum(c.values()))
root=Path(__file__).resolve().parents[1]
seen=set()
for line in (root/'logs'/'side3.log').read_text().splitlines():
    row=line.split()
    assert row[-1]=='PASS'
    n,t,origin,end,k,f,s,w,gap,done=map(int,row[:-1])
    assert n==3 and end==(5 if t==11 else 4) and origin=={11:2,17:10,20:2,21:6,22:15}[t] and not gap and done
    assert (t,k) not in seen and (f,s,w)==(first[t,k],second[t,k],waits[t,k])
    seen.add((t,k))
assert seen==set(first)
