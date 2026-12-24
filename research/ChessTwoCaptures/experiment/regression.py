"""Regression for TwoCapture. Run with python3 -B regression.py (chess==1.11.2)."""
import chess as C
from collections import Counter
from functools import lru_cache

if not __debug__:
    raise RuntimeError("Enable assertions")
sq, name, mv = C.parse_square, C.square_name, C.Move.from_uci
inside = set(range(24)) - {C.A3}
strike = C.BB_KNIGHT_ATTACKS[C.D3] | C.BB_KNIGHT_ATTACKS[C.F3]
first = {0, 6}

@lru_cache(None)
def shell(v, i):
    p = C.Board(None)
    for x, pc in C.Board().piece_map().items():
        if pc.color:
            p.set_piece_at(x, pc)
    change = ['g1h3', 'b1c3']
    if i:
        change.append('a1b1')
    if 6 <= v <= 12:
        change.append('e2e3')
    if v in (2, 8): change.append('a2b3')
    if v in (3, 9): change.append('c2d3')
    if v in (4, 10): change.append('g2f3')
    if v in (5, 11): change.append('h2g3')
    if v == 12: change.append('c3e2')
    if v in (13, 14): change.append('d2e3')
    if v == 14: change.append('d1d2')
    for u in change:
        m = mv(u)
        assert not p.piece_at(m.to_square)
        p.set_piece_at(m.to_square, p.remove_piece_at(m.from_square))
    p.turn = C.BLACK
    return p

def response(v, i, t):
    q = 'd2' if v == 14 else 'd1'
    froms = [
        ['b1', 'c3' if i else 'a1', q, 'c3', 'h1', 'h1', 'h1', 'h1'],
        ['c3', 'c1', q, 'c1' if v == 14 else q, 'c3' if v == 6 else q, 'h3', 'f1', 'h1'],
        ['g2', 'a2', 'b2', 'f1' if v == 9 else 'c2', 'd2',
         q if v == 10 else 'g2', 'h2', 'g2']]
    return C.Move(sq(froms[t // 8][t % 8]), t)

def follow(v, i, t):
    if t < 8: return v + 1, not i
    if t < 16: return 12, i
    return {1:v+2, 3:v+3, 4:13, 5:v+4}.get(t % 8, v+5), i

def quiet(v, i):
    if v < 6: return mv('e2e3'), (v+6, i)
    if v == 13: return mv('d1d2'), (14, i)
    return mv('b1a1' if i else 'a1b1'), (v, not i)

def shut(v, i, t):
    p = shell(v, i)
    def full(text):
        return all(p.piece_at(sq(s)) for s in text.split())
    if t in [C.A1,C.G1,C.H1]: return full('a2 b2 c2 f2 g2 h2 c1 f1')
    if t == C.D1: return full('c2 d2 e2 c1 e1')
    if t == C.E1:
        return full('d1 f1 f2') and (full('d2') or full('c3')) and (full('e2') or full('e3'))
    return False

def stopped(v, i, t):
    p = shell(v, i)
    if v in first or not p.piece_at(t): return False
    f = t % 8
    if t < 8:
        return (f <= 2 and bool(p.piece_at(C.D1))) or (f >= 6 and bool(p.piece_at(C.F1)))
    if t < 16: return f in (0,1,7)
    if f in (2,4,6): return bool(p.piece_at({2:C.D2,4:C.E2,6:C.F2}[f]))
    if f in (3,5): return v in (3,4)
    return f in (1,7)

def match(p, v, i):
    # At every opponent turn check the complete friendly layout, exclusion area and EP.
    b = shell(v,i)
    assert p.turn == C.BLACK and p.ep_square is None and not p.is_attacked_by(C.BLACK,C.E1)
    assert p.occupied_co[C.WHITE] == b.occupied_co[C.WHITE]
    assert all(p.piece_at(a) == b.piece_at(a) for a in inside)
    if v in (3,4):
        assert not (strike & p.knights & p.occupied_co[C.BLACK])
    if v == 0:
        for a in C.scan_forward(strike & p.knights & p.occupied_co[C.BLACK]):
            assert p.pawns & p.occupied_co[C.BLACK] & C.BB_RANK_7 == C.BB_RANK_7
            assert not (p.occupied_co[C.BLACK] & ~(C.BB_RANK_7 | C.BB_RANK_8 | C.BB_SQUARES[a]))
        for x in C.scan_forward(p.occupied_co[C.BLACK] & (p.rooks|p.queens) & C.BB_FILE_D):
            assert C.between(x,C.D1) & p.pawns & p.occupied_co[C.BLACK]

def result(p, v, i, m):
    # p is the position *before* an opposing move. Return the played board
    # after our chosen reply, or None once two captures have occurred.
    t = m.to_square
    cap = p.is_capture(m)
    q = p.copy(stack=False)
    q.push(m)
    if t not in inside:
        assert not cap
        r, nxt = quiet(v,i)
        assert q.is_legal(r) and not q.is_capture(r)
    else:
        assert t != C.E1 and not shut(v,i,t) and not (v==13 and t==C.D1)
        if stopped(v,i,t):
            assert cap and not q.is_check()
            return None
        r = response(v,i,t)
        assert q.is_legal(r) and q.is_capture(r), (p.fen(),v,i,m,r)
        if cap or v not in first:
            # At a checking second capture, r witnesses nonmate. If the
            # second capture is ours, it is legal by the same test.
            return None
        nxt = follow(v,i,t)
    q.push(r)
    match(q,*nxt)
    return q,nxt

def setup(white):
    # Mirror positions only after the actual initial move when Black defends.
    stats = Counter()
    start = C.Board()
    pres = [None] if white else list(start.legal_moves)
    for initial in pres:
        p = start.copy()
        if initial:
            assert not p.is_capture(initial)
            p.push(initial)
            p = p.mirror()
        assert p.is_legal(mv('g1h3')) and not p.is_capture(mv('g1h3'))
        p.push_uci('g1h3')
        for m in p.legal_moves:
            q = p.copy(stack=False)
            cap = p.is_capture(m)
            q.push(m)
            r = mv('g2h3' if cap else 'b1c3')
            assert q.is_legal(r) and q.is_capture(r)==cap
            if cap:
                stats['setup_gxh3'] += 1
                continue
            q.push(r)
            match(q,0,False)
            stats['setup_clear'] += 1
            for n in q.legal_moves:
                stats['next_moves'] += 1
                x = result(q,0,False,n)
                if q.is_capture(n):
                    stats['hostile_first_then_recapture'] += 1
                    assert x is None
                elif n.to_square in inside:
                    assert x is not None
                    b,(v,i) = x
                    stats['intercept_'+name(n.to_square)] += 1
                    if v==13:
                        assert not b.is_attacked_by(C.BLACK,C.D1)
                    for m2 in b.legal_moves:
                        stats['intercept_followups'] += 1
                        if v==13:
                            stats['d_file_checked'] += 1
                            assert m2.to_square!=C.D1
                        result(b,v,i,m2)
                else:
                    assert x is not None and x[1]==(6,False)
                    stats['quiet_e3'] += 1
    print('White defender' if white else 'Black defender', dict(sorted(stats.items())))

def old_witnesses():
    lines = [
        'Nh3 e5 Na3 Qg5 Nb1 Qe3 Na3 Nc6 Nb1 Nb4 Na3 Nf6 Nb1 Nh5 Na3 Nf4 Nb1 Nbd3+ cxd3 Nxd3#',
        'e4 Nh6 Qg4 Na6 Qe6 Nb8 Nc3 Na6 Nb5 Nb8 Nf3 Na6 Nh4 Nb8 Nf5 Na6 Nbd6+ cxd6 Nxd6#']
    for us,line in zip([C.WHITE,C.BLACK],lines):
        b = C.Board()
        words = line.split()
        divergence = None
        for j,token in enumerate(words):
            m = b.parse_san(token)
            assert not b.is_game_over(claim_draw=True)
            assert b.is_capture(m) == (j>=len(words)-2)
            if j==len(words)-2: assert list(b.legal_moves)==[m]
            if j==(2 if us else 3):
                new = mv('b1c3' if us else 'b8c6')
                assert b.is_legal(new) and m!=new
                divergence = (j+1,token,b.san(new))
            b.push(m)
        assert b.is_checkmate() and b.turn == us
        print('Previous forced ending',C.COLOR_NAMES[us],len(words),'plies, divergence',divergence)

if __name__=='__main__':
    print('chess',C.__version__, 'coordinates relative to defender as White')
    old_witnesses()
    setup(True)
    setup(False)
