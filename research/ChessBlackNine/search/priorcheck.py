"""Cross-check early bishop and h5 handoff counts with python-chess."""
from collections import Counter
import chess
plan=['b8c6','d7d6','c8e6','g8f6','d8d7']
def verify():
    stats={x:Counter() for x in ('a6','b5','h5','a6early','b5early')}
    b=chess.Board()
    def descend(n,label=None,lower=False):
        for m in list(b.generate_legal_moves()):
            high = m.to_square>=32
            if label is None:
                if not high:
                    if n>=3:continue
                    target=None
                else:
                    t=chess.square_name(m.to_square)
                    k=b.piece_type_at(m.from_square)
                    if t in ('a6','b5') and k==chess.BISHOP:
                        target=t+('early' if n==2 else '')
                    elif t=='h5' and (n==3 or k==chess.PAWN):
                        target=t
                    else:continue
                    assert not b.is_capture(m) and k!=chess.KING
                    stats[target][n]+=1
            elif high:
                stats[label]['second']+=1
                continue
            elif lower or chess.square_name(m.from_square)==label[:2]:
                stats[label]['exit'+str(n-1)]+=1
                b.push(m)
                b.push_uci(plan[n-1])
                if n==3:descend(n+1,label,True)
                b.pop()
                b.pop()
                continue
            elif n==5:
                stats[label]['wait']+=1
                continue
            else:
                target=label
            b.push(m)
            b.push_uci(plan[n-1])
            descend(n+1,target)
            b.pop()
            b.pop()
    descend(1)
    for k,s in stats.items():
        print(k, *(s[x] for x in (2,3,'second','wait','exit2','exit3','exit4')))
if __name__=="__main__":verify()
