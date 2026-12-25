"""Independent counts up to first White landing on turn 5.
For the exceptional turn-4 targets also examine the reply and the next
White move. No use of the C++ generators or local chess abstractions.
"""
from pathlib import Path
from collections import Counter
import chess
root=Path(__file__).resolve().parents[1]
board=chess.Board()
plan=['b8c6','d7d6','c8e6','g8f6','d8d7']
answers={'e6':'f7e6','f7':'e6f7','b6':'a7b6','g6':'h7g6','h5':'g8f6'}
total=Counter()
prices=Counter()
targets=Counter()
fifth=Counter()
detail=Counter()

def inspect(m,t):
    b=board
    q=chess.piece_symbol(board.piece_type_at(m.from_square)).upper()
    label=q+t if t!='h5' else t
    detail[label,'first']+=1
    b.push(m)
    b.push_uci(answers[t])
    for n in list(b.generate_legal_moves()):
        if n.to_square>=32:
            detail[label,'next']+=1
        elif t=='h5' and n.from_square==chess.H5:
            detail[label,'exit']+=1
            b.push(n)
            b.push_uci('d8d7')
            b.pop()
            b.pop()
        else:
            detail[label,'wait']+=1
            if t=='h5':
                continue
            b.push(n)
            b.push_uci('g8f6')
            if label=='Rf7':
                for z in list(b.generate_legal_moves()):
                    if z.to_square>=32:
                        detail[label,'later']+=1
                    else:
                        detail[label,'twice']+=1
                        b.push(z)
                        b.push_uci('f7e6')
                        b.pop()
                        b.pop()
            b.pop()
            b.pop()
    b.pop()
    b.pop()

def walk(n):
    for m in list(board.generate_legal_moves()):
        if m.to_square>=32:
            total[n]+=1
            t=chess.square_name(m.to_square)
            if n==5 and t in ("a7","h7","d6"):
                assert board.is_capture(m)
                fifth[t]+=1
            if n==4:
                targets[t]+=1
                if t in answers:
                    inspect(m,t)
            if n<=3 and board.is_capture(m):
                c=0 if t[0]=='a' else 1 if t[1] in '56' else 2
                prices[n,c]+=1
        elif n<5:
            board.push(m)
            board.push_uci(plan[n-1])
            walk(n+1)
            board.pop()
            board.pop()
walk(1)
assert [total[n] for n in range(1,6)]==[0,24,1006,32221,950672]
assert [prices[3,c] for c in range(3)]==[3,11,18]
print("First White landing through turn 5", [total[i] for i in range(1,6)])
print("Turn 3 captures by cost", [prices[3,c] for c in range(3)])
print("Turn 4 targets",sorted(targets.items()))
assert [targets[t] for t in ['f7','a6','b6','e6','g6','c5','e5','h5']]==[123,2429,278,471,461,1456,2775,3283]
assert sum(targets.values())-sum(targets[t] for t in ['f7','a6','b6','e6','g6','c5','e5','h5'])==20945
for t,f in [('e6','extrae6'),('f7','extraf7'),('b6','b6'),('g6','g6')]:
    log=(root/'logs'/(f+'.log')).read_text()
    for label in sorted({s for s,_ in detail if s.endswith(t) and s!='Rf7'}):
        a,b,c=(detail[label,z] for z in ('first','next','wait'))
        print(label,a,b,c)
        assert f'First {a}, second {b}, waits {c}, PASS' in log
assert [detail['Rf7',z] for z in ('first','next','wait','later','twice')]==[2,2,36,82,690]
assert [detail['h5',z] for z in ('first','next','wait','exit')]==[3283,32576,78496,11363]
print("Rxf7 and h5 detailed counts PASS")
print("Total first-landing histories on turns 4 and 5",total[4]+total[5])
print("Turn 5, three captures permitted",sorted(fifth.items()),sum(fifth.values()))
assert fifth=={"a7":6998,"d6":13033,"h7":9950}
