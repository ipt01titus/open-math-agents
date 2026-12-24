"""One-move geometry audit on synthetic boards. See README.md for scope."""
from regression import C, Counter, inside, strike, shell, response, follow, quiet, first, stopped, shut

outside = sorted(set(C.SQUARES) - inside)
outside_mask = sum(C.BB_SQUARES[x] for x in outside)
stats = Counter()

def reflected(m):
    return C.Move(C.square_mirror(m.from_square), C.square_mirror(m.to_square), m.promotion)

def safe(p):
    # All extra enemies reside outside. Test each square and each kind
    # separately. Their mutual blocking can only remove attacks on e1.
    assert not p.occupied & outside_mask
    assert not p.is_attacked_by(C.BLACK, C.E1)
    for x in outside:
        for k in C.PIECE_TYPES:
            p.set_piece_at(x, C.Piece(k,C.BLACK))
            assert not p.is_attacked_by(C.BLACK, C.E1)
            p.remove_piece_at(x)
            stats['additional_attack_tests'] += 1

def play(p, r, cap):
    # The path of the friendly move must not depend on distant occupancy.
    assert r.from_square in inside and r.to_square in inside
    assert not C.between(r.from_square,r.to_square) & outside_mask
    assert p.is_legal(r) and p.is_capture(r)==cap
    mirror = p.mirror()
    assert mirror.is_legal(reflected(r)) and mirror.is_capture(reflected(r))==cap
    mirror.push(reflected(r))
    p.push(r)
    assert not mirror.is_attacked_by(C.WHITE, C.E8)
    assert mirror.piece_map() == p.mirror().piece_map()
    assert p.ep_square is None
    safe(p)

def audit(v,i):
    b = shell(v,i)
    stats['layouts'] += 1
    quiet_board = b.copy(stack=False)
    quiet_board.turn = C.WHITE
    r, nxt = quiet(v,i)
    play(quiet_board, r, False)
    assert quiet_board.piece_map() == shell(*nxt).piece_map()
    stats['quiet'] += 1
    seen = set()
    for x in outside:
        for k in C.PIECE_TYPES:
            if v in (3,4) and k == C.KNIGHT and C.BB_SQUARES[x] & strike:
                stats['excluded_knight_sources'] += 1
                continue
            p = b.copy(stack=False)
            p.set_piece_at(x,C.Piece(k,C.BLACK))
            assert not p.is_attacked_by(C.BLACK,C.E1)
            for m in p.generate_pseudo_legal_moves(from_mask=C.BB_SQUARES[x]):
                t = m.to_square
                cap = p.is_capture(m)
                if t not in inside:
                    assert not cap
                    continue
                if v == 13 and t == C.D1:
                    stats['excluded_d1_entries'] += 1
                    continue
                assert not shut(v,i,t) and t != C.E1
                assert p.mirror().is_pseudo_legal(reflected(m))
                stats['incoming'] += 1
                key = (t,k,cap)
                if key in seen: continue
                seen.add(key)
                stats['unique_incoming'] += 1
                q = p.copy(stack=False)
                q.push(m)
                if stopped(v,i,t):
                    assert cap and not q.is_check() and not q.mirror().is_check()
                    safe(q)
                    stats['safe_second_hits'] += 1
                    continue
                r = response(v,i,t)
                play(q,r,True)
                if v in first:
                    if cap:
                        stats['first_hit_recaptures'] += 1
                    else:
                        stats['interceptions'] += 1
                        assert q.piece_map() == shell(*follow(v,i,t)).piece_map()
                else:
                    stats['other_capturing_replies'] += 1

if __name__ == '__main__':
    for v in range(15):
        for i in [False,True]:
            audit(v,i)
    print('Synthetic geometry',dict(sorted(stats.items())))
