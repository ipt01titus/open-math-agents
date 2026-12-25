"""Print the exact quiet-first histories still owed for three hits.
Sequences use UCI and stop just after White's first landing.
The SHA manifest pins the set of checked transcripts.
"""
import chess
from collections import Counter
from pathlib import Path
import sys
logs=Path(__file__).resolve().parents[1]/'logs'
def read(tag):return (logs/(tag+'.log')).read_text().splitlines()
def key(t):return chess.square_name(t^56)
assert read("strikecheck")[-1]=='Covered 32 of 32 first captures on White turn three'
assert read("total")[-1]=='All first arrivals on turns 4 and 5 982893 PASS'
included=Counter()
for line in read('side3'):
    a,t,_,_,_,n,_,_,fail,success,result=line.split()
    assert a=='3' and fail=='0' and success=='1' and result=='PASS'
    included[3,key(int(t))]+=int(n)
assert sum(included.values())==29
# Additional quiet first landings are used only with complete logged runs.
for line in read('edgecount')[:-1]:
    t,n,seconds,waits,exits=map(int,line.split())
    assert t in (16,23) and (3,key(t)) not in included
    assert read('pre'+str(t))==[f'{t} Nf6, Qd7 on wait, PASS']
    included[3,key(t)]=n
assert sum(included.values())==183
b=chess.Board()
setup=['b8c6','d7d6']
uncovered=[]
seen=Counter()
hits=Counter()
def scan(j):
    for m in list(b.generate_legal_moves()):
        if m.to_square>=32:
            if b.is_capture(m):
                hits[j]+=1
                continue
            t=chess.square_name(m.to_square)
            seen[j,t]+=1
            if (j,t) not in included:
                uci=' '.join(z.uci() for z in b.move_stack+[m])
                uncovered.append((j,t,uci))
        elif j<3:
            b.push(m)
            b.push_uci(setup[j-1])
            scan(j+1)
            b.pop()
            b.pop()
scan(1)
assert hits=={3:32} and sum(seen.values())==998
assert all(seen[k]==v for k,v in included.items())
assert len(set(uncovered))==len(uncovered)==998-sum(included.values())
if '--uci' in sys.argv:
    for _,_,u in sorted(uncovered):print(u)
else:
    for j in (2,3):
        q=Counter(t for n,t,_ in uncovered if n==j)
        m=sum(v for (n,t),v in included.items() if n==j)+hits[j]
        print('White turn',j,'verified',m,'open',sum(q.values()),sorted(q.items()))
    print('All first arrivals through turn five',983923-len(uncovered),'of 983923, open',len(uncovered))
    print('Late geometric entries 84 + 84 checked separately')
