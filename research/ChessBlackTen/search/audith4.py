"""Cross-check the target partition from h4wait.cpp against the replies."""
from pathlib import Path
root=Path(__file__).resolve().parents[1]
def log(name):
    return (root/'logs'/f'{name}.log').read_text().splitlines()
first,*targets=log('h4wait')
assert first=='4.h5 Nf6 first 3283, exits 11363, waits 78496, exceptions 6+531 Qxe6, PASS'
remaining={int(a):int(b) for a,b in (s.split() for s in targets)}
assert len(remaining)==len(targets)==20
total=sum(remaining.values())
for t in (13, 20, 21, 17):
    row,=log(f'h4exact{t}')
    assert row.startswith(f'31 {t} 1 first 3283 second {remaining.pop(t)} nodes ') and row.endswith(' PASS')
for t,row in zip((8,9,14,15),log('h4list')):
    assert row==f'4.h5 Nf6, immediate target {t} second {remaining.pop(t)} PASS'
for row in log('h4upper'):
    t=int(row.split()[4])
    assert row==f'4.h5 Nf6, immediate target {t} PASS'
    assert remaining.pop(t)>0
# After a quiet 5.a5 or 5.a6, put the new target outside and retain
# h5 if occupied. Every surviving type can be introduced into the
# 31-square model of pre.cpp on h5. With h5 vacant use ...Qd7 and the
# two late phases instead. White has no earlier promotion.
import chess
for t in (16,24):
    assert log(f'pre{t}')==[f'{t} Nf6, Qd7 on wait, PASS']
    assert log(f'late-{t}')==[f'Core {0xffffffff^(1<<t)}, R{r}, remaining 5/3, PASS' for r in ('a8','c8')]
    b=chess.Board()
    for uci in ('b8c6','d7d6','c8e6','g8f6'):
        b.turn=chess.BLACK
        b.push_uci(uci)
    assert b.piece_at(t^56) is None
    for sq in range(32):
        b.remove_piece_at(sq)
    for k,i in [(chess.PAWN,chess.H4),(chess.KNIGHT,chess.F4),(chess.BISHOP,chess.G4),
                (chess.ROOK,chess.H4),(chess.QUEEN,chess.G4)]:
        b.set_piece_at(i,chess.Piece(k,chess.WHITE))
        assert b.is_pseudo_legal(chess.Move(i,chess.H5))
        b.remove_piece_at(i)
    assert remaining.pop(t)>0
assert not remaining,remaining
print('4.h5 first 3283, immediate second',total,'at',len(targets),'targets, 11363 exits, 78496 waits, PASS')
