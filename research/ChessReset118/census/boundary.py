"""Two legal continuations. Neither line asserts an optimal choice."""
import chess
for d,line in [(chess.BLACK, "a3 a6 b3 b6 c3 c6 h3 f6 e4 g5 Qh5#"), (chess.WHITE, "a3 a6 b3 b6 c3 c6 h3 Ra7 f3 e5 g4 Qh4#")]:
    b=chess.Board()
    moves=line.split()
    count=0
    for tok in moves[:-1]:
        assert b.outcome(claim_draw=True) is None
        m=b.parse_san(tok)
        assert count<10 and (b.turn!=d or b.is_zeroing(m))
        count+=int(b.is_zeroing(m))
        b.push(m)
    assert count==10 and b.halfmove_clock==0 and b.turn!=d
    assert b.outcome(claim_draw=True) is None
    m=b.parse_san(moves[-1])
    assert not b.is_zeroing(m)
    b.push(m)
    assert b.is_checkmate() and b.turn==d
    print(chess.Board().variation_san(b.move_stack))
