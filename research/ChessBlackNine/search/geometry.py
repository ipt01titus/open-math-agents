"""Possible arrivals from below and the stationary handoff, via python-chess."""
from pathlib import Path
import chess
root=Path(__file__).resolve().parents[1]/'logs'
plan=['b8c6','d7d6','c8e6','g8f6','d8d7','a8c8']
high=chess.BB_ALL ^ 0xffffffff
def upper(n):
    b = chess.Board()
    for uci in plan[:n]:
        b.turn = chess.BLACK
        assert b.is_legal(chess.Move.from_uci(uci))
        b.push_uci(uci)
    for sq in range(32):
        b.remove_piece_at(sq)
    b.clear_stack()
    b.castling_rights = 0
    return b

def entries(b):
    pairs = set()
    for sq in range(32):
        for kind in chess.PIECE_TYPES:
            if kind==chess.PAWN and sq<8:
                continue
            b.set_piece_at(sq,chess.Piece(kind,chess.WHITE))
            for m in b.generate_pseudo_legal_moves(from_mask=1<<sq,to_mask=high):
                t = m.to_square
                if b.piece_type_at(t)==chess.KING:
                    continue
                if kind==chess.KING and b.is_attacked_by(chess.BLACK,t):
                    continue
                pairs.add((kind,t))
            b.remove_piece_at(sq)
    return pairs

phases = {}
for n in (3,4,5,6):
    b=upper(n)
    pairs=entries(b)
    names={chess.piece_symbol(k).upper()+chess.square_name(s) for k,s in pairs}
    phases[n]=names
    row=[0]*4
    for k,t in pairs:
        cost=3 if not b.piece_at(t) else 0 if chess.square_file(t)==0 else 1 if chess.square_rank(t)<6 else 2
        row[cost]+=1
    assert row==([3,12,12,63] if n==3 else [3,16,7,58] if n==4 else [3,16,7,58])
    if n==6:
        b.turn=chess.BLACK
        b.push_uci('c8a8')
        assert b.board_fen()==upper(5).board_fen()
    print('Black turn',n,'possible arrivals',len(names),'cost 0/1/2 or quiet',row)
labels={line.split()[1] for line in (root/'groups.log').read_text().splitlines()}
labels|={line.split()[0].rstrip('.') for line in (root/'transfer.log').read_text().splitlines()}
labels|={'Ba6','Bb5','Ph5','Bh5','Qh5','Rh5','Nh5'}
for label in sorted(labels):
    assert label in phases[4],label
    assert not upper(4).piece_at(chess.parse_square(label[1:]))
print('Stationary handoff at turn five verified for',len(labels),'piece-target pairs')
special={x for x in phases[6] if x[1:] in ('h5','g5','e5','h6')}
late=[line.split()[1] for line in (root/'late.log').read_text().splitlines() if ' Ra8, PASS' in line]
assert set(late)==special and len(late)==len(special)==20
print('Rook return cases',len(special),'PASS')
allowed={(4,x) for x in ('a7','h7','d6')}
allowed.update((i,x) for i in (5,6) for x in ('a7','g7','h7','c6','d6'))
for line in (root/'three.log').read_text().splitlines():
    stage,target,num,tag,result=line.split()
    n=int(stage)
    allowed.remove((n,target))
    assert tag=='capture' and result=='PASS'
    assert upper(n).piece_at(chess.parse_square(target))
    assert sum(x[1:]==target for x in phases[n])==int(num)
assert not allowed
print('Three captures, 13 stage-target combinations, PASS')
