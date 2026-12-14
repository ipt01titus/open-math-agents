"""Replay the fixed replies and keep every legal White continuation."""
import chess
from collections import Counter,defaultdict
def root():
    b=chess.Board()
    for m in 'e4 e5 Qh5 c5 Qxe5+ Qe7 Qxe7+'.split():
        assert not b.is_game_over()
        b.push_san(m)
    return b

def tag(b):
    return (b.board_fen(),b.turn)

def walk():
    t=root()
    assert {str(m) for m in t.legal_moves}=={'g8e7','f8e7','e8e7'}
    for r in sorted(t.legal_moves,key=str):
        b=t.copy()
        b.push(r)
        undo=chess.Move(chess.E7,r.from_square)
        assert not b.is_game_over()
        for w in sorted(b.legal_moves,key=str):
            b.push(w)
            assert not b.is_game_over()
            b.push_uci(str(undo))
            assert not b.is_game_over()
            for x in sorted(b.legal_moves,key=str):
                b.push(x)
                assert not b.is_game_over()
                block=(str(w) in ('d2d3','d2d4') and str(x)=='c1g5')
                kings={m.uci() for m in b.legal_moves if m.from_square==chess.E8}
                assert block==(not kings)==('e8d8' not in kings)
                if not block:
                    b.push_uci('e8d8')
                    yield str(r),(str(w),str(x)),b.copy()
                    b.pop()
                else:
                    b.push_uci('f7f6')
                    assert not b.is_game_over()
                    for y in sorted(b.legal_moves,key=str):
                        b.push(y)
                        assert not b.is_game_over()
                        b.push_uci('e8f7' if str(y)=='g5f6' else 'e8d8')
                        yield str(r),(str(w),str(x),str(y)),b.copy()
                        b.pop()
                        b.pop()
                    b.pop()
                b.pop()
            b.pop()
            b.pop()

def check():
    allrows=defaultdict(dict)
    for r,path,b in walk():
        assert not b.is_game_over()
        assert not (b.has_kingside_castling_rights(False) or b.has_queenside_castling_rights(False))
        allrows[path][r]=b.fen(en_passant='fen')
        earlier=set()
        while b.move_stack:
            b.pop()
            assert tag(b) not in earlier
            earlier.add(tag(b))
    for path,row in allrows.items():
        assert len(row)==3 and len(set(row.values()))==1
    return {key:next(iter(value.values())) for key,value in allrows.items()}
