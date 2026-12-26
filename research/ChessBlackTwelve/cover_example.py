"""Independent geometry and simultaneous-cover check of one shell."""
from itertools import product
import chess
pcs=[2672384,262144,32,136,0,8192]
b=chess.Board.empty()
for k,x in enumerate(pcs):
    for i in chess.scan_forward(x):
        b.set_piece_at(i^56,chess.Piece(k+1,False))
b.set_piece_at(12^56,chess.Piece(chess.ROOK,True))
b.turn=False
c=[]
# Only moves bounded to the observed upper half, before exterior attacks.
for m in sorted(b.generate_legal_moves(to_mask=chess.BB_ALL^0xffffffff),key=lambda m:m.uci()):
    a=b.copy()
    a.push(m)
    k=a.king(False)
    if any(chess.BB_KING_ATTACKS[k] & (1<<s) or
           chess.BB_PAWN_ATTACKS[True][s] & (1<<k) for s in range(32)):
        continue
    c.append((m.uci(),a))
assert [m for m,a in c]==['c6e7','f7e7','f7g6','f7g8','f8e7']
print('Shell',b.fen())
print('Candidates',*[m for m,a in c])
# 52 in the C++ ledger = one R, one bishop of each color, no N or Q.
types=[(chess.ROOK,None),(chess.BISHOP,0),(chess.BISHOP,1)]
masks=[]
for k,color in types:
    ms={0}
    for s in range(32):
        if color is not None and (chess.square_file(s)+chess.square_rank(s))%2!=color:
            continue
        v=0
        for i,(_,a) in enumerate(c):
            a.set_piece_at(s,chess.Piece(k,True))
            if a.is_attacked_by(True,a.king(False)):v|=1<<i
            a.remove_piece_at(s)
        ms.add(v)
    masks.append(ms)
    print(chess.piece_name(k),color,'masks',sorted(ms),'maximum',max(x.bit_count() for x in ms))
cap=[max(x.bit_count() for x in ms) for ms in masks]
assert cap==[1,0,3]
assert sum(cap)<len(c)
assert not any((x|y|z)==((1<<len(c))-1) for x,y,z in product(*masks))
print('Sum',sum(cap),'<',len(c),'and no simultaneous cover: PASS')
