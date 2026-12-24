"""Finite local geometry audit for a defence until the first capture.
Run with python3 -B wall.py and chess==1.11.2. No external files.
Squares below are written from White's side. Black reflects the ranks.
"""
from collections import Counter
import chess as ch

def check_side(us):
    them=not us
    sq=lambda s: s if us else ch.square_mirror(s)
    name=lambda s: ch.square_name(sq(s))
    def move(uci):
        a,b=ch.parse_square(uci[:2]),ch.parse_square(uci[2:])
        return ch.Move(sq(a),sq(b))
    def permitted(s,k):
        return ch.square_rank(sq(s))>=2 or (k==ch.KNIGHT and name(s) in ('b1','g1'))
    def plugs(board,precheck):
        for s in ch.SQUARES:
            if board.piece_at(s): continue
            for k in ch.PIECE_TYPES:
                if not permitted(s,k): continue
                if precheck and k==ch.KNIGHT and name(s) in ('d3','f3'): continue
                yield s,ch.Piece(k,them)
    king=sq(ch.E1)
    start=ch.Board()
    first=move('g1h3')
    if us:
        assert start.is_legal(first) and not start.is_capture(first)
    else:
        ms=list(start.legal_moves)
        assert len(ms)==20
        for m in ms:
            assert not start.is_capture(m)
            start.push(m)
            assert not start.is_check() and start.is_legal(first) and not start.is_capture(first)
            start.pop()
    reply={'c2':'d1c2','g2':'f1g2','d2':'d1d2','e2':'d1e2','f2':'h3f2',
           'd3':'c2d3','f3':'g2f3'}
    count=Counter()
    checks=Counter()
    for out in (False,True):
        base=ch.Board(None)
        for t,pc in start.piece_map().items():
            if pc.color==us:base.set_piece_at(t,pc)
        base.turn=them
        for uci in (['g1h3','b1a3'] if out else ['g1h3']):
            m=move(uci)
            base.remove_piece_at(m.from_square)
            base.set_piece_at(m.to_square,ch.Piece(ch.KNIGHT,us))
        shuttle=move('a3b1' if out else 'b1a3')
        # A previous solitary attack is only possible from one of the two knight squares.
        for s,pc in plugs(base,False):
            pre=base.copy(stack=False);pre.set_piece_at(s,pc)
            attacked=pre.is_attacked_by(them,king)
            assert attacked==(pc.piece_type==ch.KNIGHT and name(s) in ('d3','f3'))
        # A shuttle cannot expose a line to the king. Accidental captures also succeed.
        after=base.copy(stack=False);after.turn=us
        assert after.is_legal(shuttle)
        after.push(shuttle)
        for s,pc in plugs(base,True):
            other=base.copy(stack=False);other.turn=us
            other.set_piece_at(s,pc)
            if s==shuttle.to_square and pc.piece_type==ch.KING:
                # The enemy may not have ended its turn on a square attacked by this knight.
                assert other.is_attacked_by(us,s)
                continue
            assert other.is_legal(shuttle),(other,shuttle)
            other.push(shuttle)
            assert not other.is_attacked_by(them,king)
            count['shuttle_single_attackers']+=1
        # Generate the union of possible individual attackers' moves without any
        # other enemy pieces present. Other enemy pieces can only block these moves.
        # Kings may not become adjacent. Castling is treated separately in the note.
        ends={}
        for s,pc in plugs(base,True):
            pre=base.copy(stack=False);pre.set_piece_at(s,pc)
            for m in pre.generate_pseudo_legal_moves(from_mask=ch.BB_SQUARES[s]):
                t=m.to_square
                if pc.piece_type==ch.KING and ch.square_distance(king,t)<=1: continue
                cap=pre.is_capture(m)
                post=pre.copy(stack=False);post.push(m)
                kind=post.piece_type_at(t)
                if not cap: assert permitted(t,kind),(pre,m)
                count['capturing_moves' if cap else 'quiet_moves']+=1
                if post.is_check():
                    checks[(cap,name(t),ch.piece_symbol(kind))]+=1
                ends[t,kind,cap]=post
        for (t,k,cap),post in ends.items():
            count['distinct_local_endings']+=1
            attacked=post.is_check()
            choose=name(t) in reply
            assert not attacked or choose
            if choose and k==ch.KING:
                # An enemy king cannot legally end its turn on any of these
                # seven directly guarded squares, even with other men present.
                assert post.is_attacked_by(us,t)
                choose=False
            if choose:
                m=move(reply[name(t)])
                assert post.is_capture(m) and post.is_legal(m),(post,m)
                assert cap==(name(t) not in ('d3','f3'))
                solved=post.copy(stack=False)
                solved.push(m)
                assert not solved.is_attacked_by(them,king)
            # Even allow the vacated source to contain an arbitrary other enemy.
            # Scan every potential single remaining attacker both before and after
            # the reply. A slider attack with several enemies would still occur
            # when all enemies other than this one and the mover were removed.
            for s,pc in plugs(base,True):
                if s==t: continue
                post.set_piece_at(s,pc)
                attackers=post.attackers_mask(them,king)
                assert attackers==(ch.BB_SQUARES[t] if attacked else 0),(post,attackers)
                count['secondary_attack_tests']+=1
                if choose:
                    assert post.is_legal(m),(post,m)
                    solved.set_piece_at(s,pc)
                    assert not solved.is_attacked_by(them,king),(solved,m)
                    solved.remove_piece_at(s)
                    count['reply_safety_tests' if attacked else 'extra_reply_safety_tests']+=1
                post.remove_piece_at(s)
        # Negative control. A rook behind the pawn wall on g1 is not permitted.
        fake=base.copy(stack=False);fake.turn=us
        for s,k in [('g1',ch.ROOK),('g2',ch.KNIGHT),('e8',ch.KING)]:
            fake.set_piece_at(sq(ch.parse_square(s)),ch.Piece(k,them))
        assert fake.is_checkmate() and not fake.is_legal(move('f1g2'))
        count['negative_controls']+=1
    print(ch.COLOR_NAMES[us],dict(count))
    for (cap,t,k),n in sorted(checks.items()):
        print('  ', 'capture' if cap else 'quiet',k,t,n,'reply',reply[t])
    return count,checks

if __name__=='__main__':
    if not __debug__: raise RuntimeError('Assertions must be enabled')
    print('python-chess',ch.__version__,'squares normalized to White')
    white=check_side(ch.WHITE)
    black=check_side(ch.BLACK)
    assert white==black
    print('Both colours passed')
