"""Re-enumerate White's first captures on turns four and five.
For the handoffs, follow the indicated Black moves until a second
landing or the end of the exact part, recording counts by captured
White type or the type retained on b7 (K encodes an empty upper half).
"""
import chess
from collections import Counter
moves=['b8c6','d7d6','c8e6','g8f6','d8d7']
# target, Black recapturing origin, stage (number of Black setup moves)
lines={4:{'a7':('a8',4),'c6':('b7',5),'d6':('c7',4),'e7':('d8',4),
          'g7':('f8',5),'h7':('h8',5),'e6':('f7',5),'b7':('a8',5)},
       5:{'g7':('f8',5),'c6':('b7',5),'f6':('e7',5),'e6':('f7',5),'b7':('a8',5)}}
b=chess.Board()
e6steps=Counter()
first,waits,second,allhits=Counter(),Counter(),Counter(),Counter()
def follow(n,target,invader,seated,j,last):
    for mov in list(b.generate_legal_moves()):
        slot=(n,target,5 if target=='b7' and (not seated or mov.from_square==chess.B7) else invader)
        if mov.to_square>=32:
            second[slot]+=1
            if target=="e6":e6steps[j,"second"]+=1
            continue
        b.push(mov)
        b.push_uci(moves[j])
        waits[slot]+=1
        if target=="e6":e6steps[j,"wait"]+=1
        if j+1<last:
            follow(n,target,invader,seated and mov.from_square!=chess.B7,j+1,last)
        b.pop()
        b.pop()
def collect(n):
    for mov in list(b.generate_legal_moves()):
        if mov.to_square<32:
            if n<5:
                b.push(mov)
                b.push_uci(moves[n-1])
                collect(n+1)
                b.pop()
                b.pop()
            continue
        if n<4 or not b.is_capture(mov):continue
        target=chess.square_name(mov.to_square)
        allhits[n,target]+=1
        if target not in lines[n]:continue
        kind=b.piece_type_at(mov.from_square)-1
        first[n,target,kind]+=1
        origin,last=lines[n][target]
        b.push(mov)
        b.push_uci(origin+('b8' if target=='b7' else target))
        follow(n,target,kind,target=='b7',n-1,last)
        b.pop()
        b.pop()
collect(1)
for n in (4,5):
    print(n, sorted((t,v) for (j,t),v in allhits.items() if j==n),
        'all first hits', sum(v for (j,t),v in allhits.items() if j==n))
for k in sorted(set(first)|set(second)|set(waits)):
    print(*k, first[k],second[k],waits[k])

# Compare the C++ handoff counters against the independently generated sets.
from pathlib import Path
root=Path(__file__).resolve().parents[1]/'logs'
assert sum(v for (n,t),v in allhits.items() if n==4)==2002
assert sum(v for (n,t),v in allhits.items() if n==5)==82986
assert {t for n,t in allhits if n==4}==set(lines[4])|{'f7'}
assert {t for n,t in allhits if n==5}==set(lines[5])|{'a7','h7','d6'}
def passed(name):
    for line in (root/(name+'.log')).read_text().splitlines():
        terms=line.split()
        assert terms[-1]=='PASS'
        yield terms[:-1]
seen=set()
for name in ['midblock','midc6','midf6','midb']:
    for row in passed(name):
        if name=='midb':
            n,k,a,b1,c,gap,done=map(int,row)
            target='b7'
        else:
            n,t,origin,end,k,a,b1,c,gap,done=map(int,row)
            target=chess.square_name(t^56)
            assert lines[n][target]==(chess.square_name(origin^56),end)
        key=(n,target,k)
        assert not gap and done and key not in seen
        seen.add(key)
        assert (a,b1,c)==(first[key],second[key],waits[key])
assert seen=={key for key in set(first)|set(second)|set(waits) if key[1]!='e6'}
pooled,=passed('midpool')
assert [int(pooled[i].rstrip(',')) for i in [5,12,13,14]]==[e6steps[3,'second'],allhits[4,'e6']+allhits[5,'e6'],e6steps[4,'second'],e6steps[4,'wait']]
lo,hi,qh5=passed('midinstant')
assert lo[:2]==['0','25'] and hi[:2]==['25','32'] and qh5[:4]==['5.Qh5+','g6','histories','16']
assert sum(int(row[3]) for row in (lo,hi,qh5))==e6steps[3,'second']
assert [int(row[11]) for row in passed('midline')]==[109,1]
