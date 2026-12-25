"""Independent first-arrival and reply audit using python-chess.
No local proof search is used here. Every tested geometric first move
is a pseudo-legal entry from a lower square with no other White man.
When Black replies, add any single exterior slider or knight in turn
to check safety. This covers all hypothetical exterior attacks on e8.
"""
from collections import Counter
import chess
from pathlib import Path

root=Path(__file__).resolve().parents[1]
def verified(label,row):
    lines=(root/'logs'/f'late-{label}.log').read_text().splitlines()
    assert row in lines and len(lines)==2,(label,row,lines)
prior=(root.parent/'ChessBlackNine'/'logs'/'three.log').read_text().splitlines()
def check_omission(t,r,tag=None):
    i=t^56
    text='G6 ' if i==31 else ''
    verified(tag or str(i),f'Core {0xffffffff^(1<<i)}, R{r}, {text}remaining 5/3, PASS')


def setup(phase):
    b = chess.Board()
    moves = ["b8c6", "d7d6", "c8e6", "g8f6", "d8d7", "a8c8"]
    for uci in moves[:phase]:
        b.turn = chess.BLACK
        b.push_uci(uci)
    b.clear_stack()
    b.castling_rights=0
    for sq in range(32):
        b.remove_piece_at(sq)
    return b

def entries(b):
    pairs=set()
    for sq in range(32):
        for kind in chess.PIECE_TYPES:
            if kind==chess.PAWN and sq<8:continue
            b.set_piece_at(sq,chess.Piece(kind,chess.WHITE))
            for m in b.generate_pseudo_legal_moves(from_mask=1<<sq,to_mask=chess.BB_ALL ^ 0xffffffff):
                dest=m.to_square
                if b.piece_type_at(dest)==chess.KING:continue
                if kind==chess.KING and b.is_attacked_by(chess.BLACK,dest):continue
                pairs.add((kind,dest))
            b.remove_piece_at(sq)
    return pairs

def check_reply(b,move):
    b.turn=chess.BLACK
    b.push_uci(move)
    assert b.king(chess.BLACK)==chess.E8
    assert not b.is_attacked_by(chess.WHITE,chess.E8)
    for sq in range(32):
        for kind in (chess.QUEEN,chess.KNIGHT):
            b.set_piece_at(sq,chess.Piece(kind,chess.WHITE))
            assert not b.is_attacked_by(chess.WHITE,chess.E8)
            b.remove_piece_at(sq)
    b.clear_stack()

old={'a7','c6','d6','g7','h7'}
recapture={'e6':'f7','f6':'e7','b6':'c7','g6':'h7','h6':'g7'}
omit={'a6','a5','b5','c5','d5','e5','f5','g5','h5'}
for phase in (5,6):
    b=setup(phase)
    r='a8' if phase==5 else 'c8'
    other='c8' if phase==5 else 'a8'
    back=r+other
    pairs=entries(b)
    assert len(pairs)==84
    row=Counter()
    for k,t in sorted(pairs):
        target=chess.square_name(t)
        capture=b.piece_at(t) is not None
        a=b.copy()
        a.set_piece_at(t,chess.Piece(k,chess.WHITE))
        if target in old:
            assert capture
            amount=sum(1 for _,s in pairs if s==t)
            assert f'{phase} {target} {amount} capture PASS' in prior
            row['prior']+=1
            continue
        if target in recapture:
            assert capture==(target in ('e6','f6')) and k!=chess.KING
            amount=sum(1 for _,s in pairs if s==t)
            tag='capture' if capture else 'quiet'
            assert amount==4
            verified(target,f'First {tag} on {target}, take from {recapture[target]}, R{r}, pairs {amount}, remaining 5/{3-capture}, PASS')
            if target=='h6':
                z=a.copy()
                check_omission(t,r,'alt23')
                check_reply(z,back)
                check_reply(z,other+r)
            check_reply(a,recapture[target]+target)
            row['recapture' if capture else 'take']+=1
        elif target=='b7':
            assert capture and k in (chess.QUEEN,chess.ROOK)
            piece=chess.piece_symbol(k).upper()
            verified('b7',f'First {piece}xb7 Rb8, both phases, remaining 5/2, PASS')
            check_reply(a,r+'b8')
            row['b7']+=1
            continue
        else:
            assert not capture and target in omit
            check_omission(t,r)
            if target=='h5':
                check_reply(a,'g7g6')
            row['omit']+=1
        check_reply(a,back)
        check_reply(a,other+r)
    assert row==Counter(prior=16,recapture=8,b7=2,take=12,omit=46)
    print('R'+r,sorted(row.items()),'verified',sum(row.values()),'of',len(pairs),'PASS')
