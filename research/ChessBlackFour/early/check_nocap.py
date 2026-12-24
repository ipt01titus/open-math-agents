"""Cross-check the early entries against Black with no immediate capture."""
from collections import Counter
import chess

def key(b):
    return b.board_fen(), b.castling_rights, b.ep_square

seen = set()
miss = Counter()
b = chess.Board()
zone = (chess.BB_RANK_8 | chess.BB_RANK_7 |
        (chess.BB_RANK_6 & ~chess.BB_FILE_A & ~chess.BB_FILE_H))

def visit(k):
    pos = key(b)
    if pos in seen:
        return
    seen.add(pos)
    for m in list(b.generate_legal_moves()):
        if zone & chess.BB_SQUARES[m.to_square]:
            b.push(m)
            if not any(b.generate_legal_captures()):
                miss[chess.square_name(m.to_square)]+=1
                print(' '.join(t.uci() for t in b.move_stack))
            b.pop()
        elif k<3:
            b.push(m)
            b.push_uci(["b8c6","d7d6","c8e6"][k])
            visit(k+1)
            b.pop()
            b.pop()

if __name__=="__main__":
    visit(0)
    print(miss)
    assert miss=={"b7":8, "e6":2}
