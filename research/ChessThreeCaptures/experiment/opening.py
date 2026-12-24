"""Finite opening verification for the three-capture barrier. Requires chess 1.11.2."""
from collections import Counter
import json
from pathlib import Path
import chess as C

if not __debug__:
    raise RuntimeError("Run with assertions enabled")
HERE = Path(__file__).parent
BOOK = json.loads((HERE / 'opening.json').read_text())
LOCAL = 0x7effff  # a1..h2 and b3..g3
uci = C.Move.from_uci
MAIN = ('b1c3','d2d3','d1d2','e2e3','g1f3')
stats = Counter()
roots = set()
seen = set()
royal = {}
used = set()

def key(p):
    # No move counter or repetition data needed. Check *all* legal moves,
    # even in the event of a draw, and decline optional claims.
    return (p.pawns, p.knights, p.bishops, p.rooks, p.queens, p.kings,
            p.occupied_co[True], p.occupied_co[False], p.turn,
            p.castling_rights, p.ep_square, p.promoted)

def local(p):
    assert not p.occupied_co[C.WHITE] & ~LOCAL
    assert not p.occupied_co[C.BLACK] & LOCAL
    return ''.join(p.piece_at(s).symbol() if p.occupied_co[C.WHITE] & (1<<s)
                   else '.' for s in range(24))

def defend(p,n,plan):
    r = uci(plan[0])
    assert p.turn and p.is_legal(r), (p.fen(),n,plan)
    cap = p.is_capture(r)
    p.push(r)
    if n > cap:
        visit(p,n-cap,plan[1:])
    else:
        stats['finishing captures'] += 1
    p.pop()

def visit(p,n,plan):
    """Attacker to move with n captures remaining, defender represented by White."""
    assert not p.turn and p.ep_square is None and 1 <= n <= 3
    if not plan:
        roots.add((local(p),n))
        stats['transfers'] += 1
        return
    k = (key(p),n,plan)
    if k in seen:
        return
    seen.add(k)
    b = local(p)
    stats['states with '+str(n)+' left'] += 1
    for m in p.generate_legal_moves():
        cap = p.is_capture(m)
        t = m.to_square
        p.push(m)
        stats['legal opponent moves'] += 1
        if cap and n == 1:
            assert not p.is_checkmate()
            stats['third hostile captures'] += 1
        elif not (LOCAL >> t & 1):
            assert not cap
            seq = plan
            if n == 3 and plan == MAIN[2:] and len(p.attackers(C.BLACK,C.F2)) >= 2:
                stats['e3 before Qd2'] += 1
                seq = ('e2e3','d1d2','g1f3')
            defend(p,n,seq)
        elif n-cap == 1 and any(p.generate_legal_captures()):
            stats['finishing captures'] += 1
        else:
            assert n-cap > 0
            name = C.square_name(t)
            entry = str(n)+b
            used.add((entry,name))
            line = BOOK[entry][name]
            if line == 'king':
                assert n-cap == 2 and t == C.F2
                royal[key(p)] = p.copy(stack=False)
                stats['Kxf2 calls'] += 1
            else:
                r = uci(line.split()[0])
                assert p.is_capture(r) and r.to_square == t
                defend(p,n-cap,tuple(line.split()))
        p.pop()

def opening():
    # Black's task includes an unrestricted first White move. Mirroring
    # exchanges the two colors and the ranks, preserving files and rights.
    initial = C.Board()
    first = set()
    for m in initial.generate_legal_moves():
        assert not initial.is_capture(m)
        q = initial.copy(stack=False)
        q.push(m)
        first.add(key(q.mirror()))
    assert len(first)==20
    # The mirrored initial board is the ordinary setup with Black to move.
    # Its first ply is exactly the set just computed.
    start = initial.mirror()
    check = set()
    for m in start.generate_legal_moves():
        start.push(m)
        check.add(key(start))
        start.pop()
    assert check==first
    defend(initial,3,MAIN)  # White defender
    print('White root verified up to transfers',dict(stats),flush=True)
    visit(start,3,MAIN)  # Black defender
    print('Both roots up to transfers',dict(stats),flush=True)
    print('Distinct Kxf2 calls',len(royal),'distinct policy entries',len(used),flush=True)
    return roots,royal

if __name__ == '__main__':
    opening()
