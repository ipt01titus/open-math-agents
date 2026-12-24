"""Small-depth independent test using python-chess 1.11.2."""
from collections import Counter
import chess
def holds(b,defender,left):
    tally[b.turn==defender]+=1
    if b.turn==defender and b.is_stalemate():
        return True
    choices=[]
    for m in b.legal_moves:
        if b.turn==defender and not b.is_zeroing(m):
            continue
        choices.append(m)
    if b.turn==defender:
        choices.sort(key=lambda m:(not b.is_capture(m), 'edchbagf'.index(chess.FILE_NAMES[chess.square_file(m.from_square)])))
    def follow(m):
        residual=left-int(b.is_zeroing(m))
        b.push(m)
        result=holds(b,defender,residual) if residual else not (b.turn==defender and b.is_checkmate())
        b.pop()
        return result
    return (any if b.turn==defender else all)(follow(m) for m in choices)
for n in range(1,6):
    for defender in (chess.WHITE,chess.BLACK):
        tally=Counter()
        assert holds(chess.Board(),defender,n)
        print(n,'white' if defender else 'black',tally[False],tally[True])
