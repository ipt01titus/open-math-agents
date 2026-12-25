"""Third-turn quiet first landings on either edge. Count fourth turns."""
import chess
from pathlib import Path
from collections import Counter
b=chess.Board()
setup=['b8c6','d7d6','c8e6','g8f6']
targets=(chess.A6,chess.H6)
groups=Counter()
first,second,waits,depart=Counter(),Counter(),Counter(),Counter()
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
        if m.to_square not in targets:continue
        assert not b.is_capture(m)
        t=m.to_square^56
        first[t]+=1
        b.push(m)
        b.push_uci(setup[j])
        for a in list(b.generate_legal_moves()):
            if a.to_square>=32:
                second[t]+=1
                groups[t,a.to_square^56,b.piece_type_at(a.from_square)-1]+=1
            else:
                waits[t]+=1
                if a.from_square==m.to_square:depart[t]+=1
                b.push(a)
                b.push_uci(setup[j+1])
                b.pop()
                b.pop()
        b.pop()
        b.pop()
scan(0)
root=Path(__file__).resolve().parents[1]

intervals={16:[(0,21),(21,31),(31,32)],23:[(0,31),(31,32)]}
lines=[]
for t in sorted(first):
    covered=0
    for lo,hi in intervals[t]:
        count=sum(n for (k,s,x),n in groups.items() if k==t and lo<=s<hi)
        covered+=count
        lines.append(f'{lo} {hi} {t} Be6 {first[t]} second {count} waits {waits[t]} of which departures {depart[t]} Nf6 PASS')
    assert covered==second[t]
    print(t,first[t],second[t],waits[t],depart[t])
assert (root/'logs'/'edge3.log').read_text().splitlines()==lines
print(sum(first.values()),sum(second.values()),sum(waits.values()),sum(depart.values()),'PASS')
