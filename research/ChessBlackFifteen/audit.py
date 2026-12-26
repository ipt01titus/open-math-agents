"""Independent python-chess audit of the closed b7 retreat frontier.

Recorded PASS rows are recursively certified by the C++ solver. This
audit independently regenerates the first-event sets, checks their
capture charges, and verifies the explicit black replies for all
possible exterior attacks. It does NOT re-implement the recursive
certificate search.

Run: python audit.py (python-chess 1.11.2).
"""
from pathlib import Path
import collections
import sys
import chess

HERE = Path(__file__).resolve().parent
P,N,B,R,Q,K = range(6)
UP = chess.BB_ALL ^ 0xffffffff
DOWN = 0xffffffff
sq = lambda i: i ^ 56
name = lambda i: chess.square_name(sq(i))
color = lambda i: ((i >> 3) ^ i) & 1
def put(b, i, k, white=True):
    b.set_piece_at(sq(i), chess.Piece(k+1, white))

stock0 = collections.Counter({(N,0):2, (R,0):2, (B,0):1, (B,1):1, (Q,0):1})
def cls(k, t):
    return k, color(t) if k == B else 0
safety_checks = 0

def uniform_safe(b, stock=stock0):
    global safety_checks
    king=b.king(chess.BLACK)
    assert king is not None
    assert not b.is_attacked_by(chess.WHITE, king), b.board_fen()
    # Adding more outside men cannot create any attack from an existing
    # source that was absent with just that source and the actual core.
    for i in range(32,64):
        if b.piece_at(sq(i)):
            raise AssertionError("an exterior square was not abstracted")
        for k in range(6):
            if k in (N,R,B,Q) and stock[cls(k,i)] <= 0:
                continue
            if k == P and i>=56:
                continue
            put(b,i,k)
            assert not b.is_attacked_by(chess.WHITE,king),(b.board_fen(),name(i),k)
            b.remove_piece_at(sq(i))
            safety_checks += 1

def reply(b, f, t, stock=stock0):
    a=b.copy(stack=False);a.turn=chess.BLACK
    m=chess.Move(sq(f),sq(t))
    assert a.is_pseudo_legal(m),(a.fen(),m.uci())
    assert not (chess.between(sq(f),sq(t)) & DOWN)
    # No en-passant threat after our two-square pawn replies: the only
    # upper white man must not be a pawn on rank five.
    if a.piece_type_at(m.from_square)==chess.PAWN and abs(t-f)==16:
        assert not (a.pieces_mask(chess.PAWN,chess.WHITE)&chess.BB_RANK_5)
    a.push(m)
    uniform_safe(a,stock)
    a.turn=chess.WHITE;a.clear_stack()
    return a

def setup(phase):
    b=chess.Board()
    for i in range(32,64): b.remove_piece_at(sq(i))
    b.castling_rights=0
    for f,t in [(1,18),(11,19),(2,20),(6,21),(3,11)]:
        b=reply(b,f,t)
    if phase:b=reply(b,0,2)
    return b

def root(first):
    boards=[]
    for phase in (0,1):
        a=setup(phase)
        # A first capture on b7 can consume the b-pawn only.
        assert a.piece_at(sq(9)) == chess.Piece(chess.PAWN,chess.BLACK)
        put(a,9,first)
        reserve=stock0.copy();reserve[cls(first,9)]-=1
        a=reply(a,2 if phase else 0,1,reserve)
        boards.append(a)
    assert boards[0].board_fen()==boards[1].board_fen()
    return boards[0]

def retreat():
    qs=root(Q);rs=root(R)
    for a in (qs,rs):
        # The piece can leave only along the b-file; the Sc6 blocker
        # rules out the descending diagonal to the queen's flank.
        a.turn=chess.WHITE
        exits={m.to_square for m in a.generate_pseudo_legal_moves(from_mask=1<<sq(9), to_mask=DOWN)}
        assert exits == {chess.B1,chess.B2,chess.B3,chess.B4}
        a.remove_piece_at(sq(9))
    assert qs.board_fen()==rs.board_fen()
    a=reply(qs,1,17);b=reply(a,17,9)
    assert reply(b,9,17).board_fen()==a.board_fen()
    print("Both original rook phases, both Q/R retreats, Rb8-b6 and reversible Rb6-b7: PASS")
    # Reachable pre-first-capture pawns cannot change files:
    # all black men are on ranks 5--8 and white destinations were low.
    # This sharper restriction is NOT needed by the table proof.
    cases=set()
    for p in (chess.B2,chess.B3,chess.B4):
        for start in range(32):
            z=setup(0)
            z.set_piece_at(p,chess.Piece(chess.PAWN,chess.WHITE))
            if start==p: continue
            z.set_piece_at(start,chess.Piece(chess.QUEEN,chess.WHITE))
            z.turn=chess.WHITE
            m=chess.Move(start,chess.B7)
            if not z.is_pseudo_legal(m):continue
            z.push(m)
            z.turn=chess.BLACK
            z.push(chess.Move(chess.A8,chess.B8))
            z.turn=chess.WHITE
            for mv in z.generate_pseudo_legal_moves(from_mask=chess.BB_B7,to_mask=DOWN):
                cases.add((chess.square_name(p),chess.square_name(mv.to_square)))
    assert cases=={('b2','b3'),('b2','b4'),('b3','b4')}
    print("Actual pre-first-capture b-pawn / queen-exit pairs:",sorted(cases),"PASS")
    return {17:a,9:b}

def stacked_rooks():
    # The second rook and the b-pawn have not moved during the
    # first Rxb7 and the immediately following Qxc6 or Rxb8.
    # Dropping all other lower blockers overapproximates the two paths.
    pairs=set()
    for p in (chess.B2,chess.B3,chess.B4):
        for f in (chess.B1,chess.B2,chess.B3,chess.B4):
            for r in (chess.B1,chess.B2,chess.B3,chess.B4):
                if len({p,f,r})!=3:continue
                a=chess.Board.empty()
                a.set_piece_at(p,chess.Piece(chess.PAWN,chess.WHITE))
                a.set_piece_at(f,chess.Piece(chess.ROOK,chess.WHITE))
                a.set_piece_at(r,chess.Piece(chess.ROOK,chess.WHITE))
                a.set_piece_at(chess.B7,chess.Piece(chess.PAWN,chess.BLACK))
                if not (a.attacks_mask(f)&chess.BB_B7):continue
                a.remove_piece_at(f)
                # The remaining rook must be able to hit b7 as its
                # very next landing. The same condition is necessary
                # for an immediate second rook capture on b8.
                if not (a.attacks_mask(r)&chess.BB_B7):continue
                pairs.add(tuple(chess.square_name(s) for s in (p,f,r)))
    assert pairs=={('b2','b4','b3')}
    print("Only possible immediate double-rook b-file stack: pawn b2, first rook b4, remaining rook b3 PASS")

def events(b):
    ans={}
    for i in range(32,64):
        for k in range(6):
            if k==P and i>=56:continue
            a=b.copy(stack=False);a.turn=chess.WHITE
            put(a,i,k)
            for m in a.generate_pseudo_legal_moves(from_mask=1<<sq(i),to_mask=UP):
                t=m.to_square^56
                if b.piece_type_at(m.to_square)==chess.KING:continue
                if k==K:
                    c=a.copy(stack=False);c.push(m)
                    if c.is_attacked_by(chess.BLACK,m.to_square):continue
                assert not m.promotion
                ans[t,k]=4,3-int(b.color_at(m.to_square)==chess.BLACK)
    return ans

def table(boards):
    total=0
    for rook,b in boards.items():
        required=events(b);listed={};wins={}
        paths=sorted((HERE/'logs').glob(f'departAll-{rook}*.log'))
        assert paths,rook
        for path in paths:
            rows=[l.split() for l in path.read_text().splitlines() if l.strip()]
            assert rows[0][0:2]==['departure',str(rook)]
            assert rows[0][4:]==['budget','5','3','reserve','122']
            count=gap=0
            for v in rows[1:-1]:
                assert v[0]=='next' and v[6]=='reply'
                t,k,d,h=map(int,v[1:5]);key=t,k
                assert key in required and required[key]==(d,h),(path,key)
                listed[key]=(d,h);count+=1
                if v[5]=='OPEN':gap+=1;continue
                assert v[5]=='PASS'
                f,u,forgot=map(int,v[7:10])
                assert forgot in (-1,t)
                a=b.copy(stack=False);put(a,t,k)
                stock=stock0.copy()
                if k in (N,R,B,Q):stock[cls(k,t)]-=1
                if forgot!=-1:assert u!=t
                reply(a,f,u,stock)
                wins[key]=f,u
            assert rows[-1][:3]==['phase',str(count),str(gap)],path
        assert set(listed)==set(required),(rook,set(required)-set(listed))
        assert set(wins)==set(required),(rook,set(required)-set(wins))
        assert len(wins)==(80 if rook==17 else 83)
        total+=len(wins)
        print(f"R{name(rook)}: {len(wins)}/{len(required)} charged events PASS; all first replies universally legal")
    assert total==163
    print("Total:",total,"of 163 events certified; independent single-exterior-attack safety tests:",safety_checks,"PASS")

if __name__=='__main__':
    table(retreat());stacked_rooks()
