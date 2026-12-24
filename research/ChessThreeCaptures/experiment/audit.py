"""Independent python-chess replay for a stationary three-capture certificate.

Each layout begins on the opponent's turn with the defender occupying a
subset of ranks 1 and 2, b3..g3, and no other defender. The defender is
represented by White. Every move is replayed with the colors reversed and
ranks mirrored. All opposing pieces are outside the region, except during
the reply to one entry. Enumerating external attackers individually is an
overestimate because further occupants can only block their paths.
"""
import json
from collections import Counter
from pathlib import Path
import chess as C

if not __debug__:
    raise RuntimeError("Enable assertion checking")

LOCAL = set(range(16)) | set(range(C.B3, C.G3+1))
OUTSIDE = set(C.SQUARES)-LOCAL
MASK = sum(C.BB_SQUARES[s] for s in OUTSIDE)
ROYAL = C.Piece(C.KING, C.WHITE)
ENEMIES = tuple(C.Piece(k,C.BLACK) for k in C.PIECE_TYPES)
stats = Counter()

def layout(p,depth):
    return str(depth)+''.join(p.piece_at(x).symbol() if p.piece_at(x) else '.' for x in range(24))

def shell(key):
    board=C.Board(None)
    for x,piece in enumerate(key[1:]):
        if piece != '.':
            assert x in LOCAL and piece.isupper()
            board.set_piece_at(x,C.Piece.from_symbol(piece))
    board.turn=C.BLACK
    assert board.piece_at(C.E1)==ROYAL and len(board.pieces(C.KING,C.WHITE))==1
    assert layout(board,int(key[0]))==key
    return board

def mirror_move(m):
    return C.Move(C.square_mirror(m.from_square),C.square_mirror(m.to_square),m.promotion)

def safe(p):
    """No known or additionally possible distant piece can check White."""
    king=p.king(C.WHITE)
    assert king is not None
    assert not p.occupied&MASK and not p.is_attacked_by(C.BLACK,king),p
    for s in OUTSIDE:
        for piece in ENEMIES:
            p.set_piece_at(s,piece)
            assert not p.is_attacked_by(C.BLACK,king),(p.fen(),s,piece)
            p.remove_piece_at(s)
            stats['additional_piece_tests']+=1

def play(p,r,cap):
    assert p.turn==C.WHITE
    assert {r.from_square,r.to_square}<=LOCAL
    assert not (C.between(r.from_square,r.to_square)&MASK)
    assert p.is_legal(r) and p.is_capture(r)==cap,(p.fen(),r)
    q=p.mirror()
    rm=mirror_move(r)
    assert q.is_legal(rm) and q.is_capture(rm)==cap
    p.push(r)
    q.push(rm)
    assert p.ep_square is None and p.turn==C.BLACK
    assert q.piece_map()==p.mirror().piece_map()
    assert not q.is_attacked_by(C.WHITE,q.king(C.BLACK))
    safe(p)

def audit(cert,key):
    depth=int(key[0])
    policy=cert[key]
    p=shell(key)
    safe(p)
    stats['states']+=1
    q=p.copy(stack=False)
    q.turn=C.WHITE
    play(q,C.Move.from_uci(policy['quiet']),False)
    yield layout(q,depth)
    stats['quiet']+=1
    done=set()
    seen=set()
    for s in sorted(OUTSIDE):
        for piece in ENEMIES:
            p.set_piece_at(s,piece)
            for m in p.generate_pseudo_legal_moves(from_mask=C.BB_SQUARES[s]):
                t=m.to_square
                cap=p.is_capture(m)
                if t not in LOCAL:
                    assert not cap
                    continue
                assert t!=C.E1 and p.mirror().is_pseudo_legal(mirror_move(m))
                stats['incoming']+=1
                name=C.square_name(t)
                seen.add(name)
                check=(t,m.promotion or piece.piece_type,cap)
                if check in done:
                    continue
                done.add(check)
                q=p.copy(stack=False)
                q.push(m)
                stats['unique_incoming']+=1
                r=policy['replies'][name]
                if r=='safe':
                    assert depth==1 and cap and not q.is_check() and not q.mirror().is_check()
                    safe(q)
                    stats['harmless']+=1
                    continue
                reply=C.Move.from_uci(r)
                if reply.from_square==C.E1:
                    assert depth==1 and cap and reply.to_square==C.D1
                    if q.is_check():
                        play(q,reply,False)
                        stats['king_evasions']+=1
                    else:
                        safe(q)
                        stats['harmless']+=1
                    continue
                assert reply.to_square==t
                play(q,reply,True)
                stats['capturing_replies']+=1
                left=depth-int(cap)-1
                if left>0:yield layout(q,left)
            p.remove_piece_at(s)
    assert seen==set(policy['replies']),(key,seen ^ set(policy['replies']))

def verify(cert,roots):
    stack=list(roots)
    seen=set()
    while stack:
        key=stack.pop()
        if key in seen:continue
        seen.add(key)
        assert key in cert,key
        stack.extend(audit(cert,key))
    assert seen==set(cert)
    print(dict(sorted(stats.items())))

if __name__=='__main__':
    data=json.loads(Path(__file__).with_name('cert.json').read_text())
    verify(data,json.loads(Path(__file__).with_name('roots.json').read_text()))
