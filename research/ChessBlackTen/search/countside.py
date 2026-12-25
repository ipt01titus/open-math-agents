"""Count all legal histories that first reach b6, g6 or f6 on White turn four.
Check the prescribed replies and compare every first-piece and fifth-turn count.
"""
from pathlib import Path
from collections import Counter
import chess
b=chess.Board()
setup=['b8c6','d7d6','c8e6','g8f6']
recaptures={chess.B6:'c7b6',chess.G6:'h7g6',chess.F6:'g8f6'}
first,second,waits=Counter(),Counter(),Counter()
def scan(j):
    for m in list(b.generate_legal_moves()):
        if j<3:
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
        b.push(m)
        b.push_uci(recaptures[m.to_square])
        for x in list(b.generate_legal_moves()):
            if x.to_square>=32:
                second[key]+=1
            else:
                waits[key]+=1
                b.push(x)
                b.push_uci('d8d7' if m.to_square==chess.F6 else setup[3])
                b.pop()
                b.pop()
        b.pop()
        b.pop()
scan(0)
for k in sorted(first):print(*k,first[k],second[k],waits[k])
for c in [first,second,waits]:print(sum(c.values()))
root=Path(__file__).resolve().parents[1]
seen=set()
for line in (root/'logs'/'side4.log').read_text().splitlines():
    row=line.split()
    assert row[-1]=='PASS'
    n,t,origin,end,k,f,s,w,gap,done=map(int,row[:-1])
    assert n==end==4 and origin==(6 if t==21 else t-7) and not gap and done
    assert (t,k) not in seen and (f,s,w)==(first[t,k],second[t,k],waits[t,k])
    seen.add((t,k))
assert seen==set(first)
