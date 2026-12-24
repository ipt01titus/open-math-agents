"""Finite bridge from an early enemy on f2 to a one-capture defence.

Coordinates are relative to the defender as White. Before handle(), one
capture has already occurred. Kxf2 is the second. Every remaining branch
is played until the third capture or transferred to a verified formation.
Only the Python chess rules engine is used here. Every transferred layout
must also be checked by the separate, unbounded defence verifier.
"""
from collections import Counter
import chess as C

if not __debug__:
    raise RuntimeError("Enable assertion checking")

MASK = C.BB_RANK_1 | C.BB_RANK_2 | (C.BB_RANK_3 ^ C.BB_A3 ^ C.BB_H3)
KING_TAKES = C.Move.from_uci("e1f2")
G3 = C.Move.from_uci("g2g3")
STATS = Counter()
_verified = {}


def _layout(p):
    return "".join(p.piece_at(i).symbol() if p.occupied_co[C.WHITE] & (1 << i)
                   else "." for i in range(24))


def _next(b):
    # Return home, then restore a guard on f2 with the queen.
    if b[C.E1] != "K":
        return "f2e1"
    if b[C.E2] != "P":  # e3 was played early to stop a double attack.
        return "d1e2" if b[C.D1] == "Q" else "g2g3"
    if b[C.G3] == "P":  # The long diagonal is already closed.
        if b[C.E3] != ".":
            return "g1f3"
        return "c1e3" if b[C.D1] == "Q" else "d2e3"
    if b[C.D1] == "Q":
        return "d1d2"
    return "d2e3" if b[C.D2] == "Q" else "e3f2"


def _verify(p, b, steps):
    assert p.turn == C.BLACK and p.ep_square is None
    assert not p.occupied_co[C.BLACK] & MASK
    assert not p.occupied_co[C.WHITE] & ~MASK
    if b[C.E1] == "K" and (b[C.F2] == "Q" or
            (b[C.G3] == "P" and (b[C.F3] == "N" or b[C.E2] == "Q"))):
        STATS["transfers"] += 1
        return frozenset({(b, 1)})
    # No draws are used. Equal legal-move states can share their proof.
    key = p._transposition_key()
    if key in _verified:
        return _verified[key]
    assert steps > 0, p.fen()
    STATS["positions"] += 1
    roots = set()
    preferred = C.Move.from_uci(_next(b))
    for m in p.legal_moves:
        STATS["opponent_moves"] += 1
        capture = p.is_capture(m)
        p.push(m)
        if capture:
            # At the boundary the defender must not be mated.
            assert not p.is_checkmate(), p.fen()
            STATS["enemy_third"] += 1
        else:
            entered = bool(p.occupied_co[C.BLACK] & MASK)
            blocked = not p.is_legal(preferred)
            if (entered or blocked) and any(p.generate_legal_captures()):
                # Every legal capture ends our obligation.
                STATS["own_third"] += 1
            else:
                assert not entered, p.fen()
                # A check along h4-f2 can require g3 first.
                reply = G3 if blocked else preferred
                assert p.is_legal(reply) and not p.is_capture(reply), (p.fen(), reply)
                if blocked:
                    STATS["g3_interpositions"] += 1
                p.push(reply)
                roots.update(_verify(p, _layout(p), steps - 1))
                p.pop()
        p.pop()
    result = frozenset(roots)
    _verified[key] = result
    return result


def handle(p):
    """Check all replies beginning with Kxf2 and return the required roots."""
    assert p.turn == C.WHITE and p.is_legal(KING_TAKES) and p.is_capture(KING_TAKES)
    STATS["starts"] += 1
    q = p.copy(stack=False)
    q.push(KING_TAKES)
    return set(_verify(q, _layout(q), 5))
