"""Verify 5.h5 / 6.Nxe6 histories through 7th White turn with python-chess."""
from collections import Counter
from pathlib import Path
import chess
root=Path(__file__).resolve().parents[1]
plan=['b8c6','d7d6','c8e6','g8f6','d8d7']
first=Counter()
pairs=Counter()
replies=0
b=chess.Board()

def visit(j):
    global replies
    targets=(1<<32)-1 if j<4 else chess.BB_H5
    for m in list(b.generate_legal_moves(to_mask=targets)):
        k=b.piece_type_at(m.from_square)
        b.push(m)
        b.push_uci(plan[j])
        if j<4:
            visit(j+1)
        else:
            first[k]+=1
            if k in (chess.BISHOP,chess.QUEEN):
                for v in list(b.generate_legal_moves(to_mask=chess.BB_E6)):
                    t=b.piece_type_at(v.from_square)
                    assert t!=chess.ROOK
                    if t!=chess.KNIGHT:continue
                    pairs[k]+=1
                    b.push(v)
                    b.push_uci('d7e6')
                    replies+=b.legal_moves.count()
                    b.pop()
                    b.pop()
        b.pop()
        b.pop()
visit(0)
assert [first[k] for k in chess.PIECE_TYPES]==[33415,2164,3833,42,50281,0]
assert pairs=={chess.BISHOP:28,chess.QUEEN:1012}
assert replies==43608
row,=(root/'logs'/'h5concrete.log').read_text().splitlines()
assert row.startswith(f'5.Bh5 {first[chess.BISHOP]}, 5.Qh5 {first[chess.QUEEN]}, 6.Rxe6 0, 6.Nxe6 {pairs[chess.BISHOP]}+{pairs[chess.QUEEN]}, Qxe6, replies {replies}, ') and row.endswith(', PASS')
print('First h5',sum(first.values()),'exceptional knight captures',sum(pairs.values()),'replies',replies,'PASS')
