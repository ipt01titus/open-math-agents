"""Cross-check the opening counts, local entry sets and Sixth PGN, using python-chess."""
from collections import Counter
from pathlib import Path
import chess
import chess.pgn

root = Path(__file__).resolve().parents[1]
plan = ['b8c6','d7d6','c8e6','g8f6','d8d7','a8c8']
low = 0xffffffff
high = chess.BB_ALL ^ low
tally = Counter()
extra = Counter()
second = Counter()

def walk(b, n):
    for m in list(b.generate_legal_moves()):
        if m.to_square < 32:
            if n < 4:
                b.push(m)
                b.push_uci(plan[n-1])
                walk(b,n+1)
                b.pop()
                b.pop()
            continue
        tag = 'quiet'
        if b.is_capture(m):
            tag = 'charged' if m.to_square in [chess.E6,chess.F7] else 'free'
        tally[n, tag] += 1
        if n==2:
            second[b.piece_type_at(m.from_square)==chess.QUEEN] += 1
        if n == 4 and m.to_square in [chess.G7,chess.D6]:
            b.push(m)
            b.push_uci('f8g7' if m.to_square==chess.G7 else 'd8d6')
            extra[m.to_square] += 1
            assert not any(b.generate_legal_moves(from_mask=b.queens,to_mask=chess.BB_F7))
            b.pop()
            b.pop()

walk(chess.Board(),1)
for n,total in enumerate((0,24,1006,32221),1):
    row = [tally[n,k] for k in ('quiet','free','charged')]
    assert sum(row)==total
    if n==3:
        assert row==[974,27,5]
    print('Turn',n,'quiet, free, charged',*row)
assert (extra[chess.G7],extra[chess.D6])==(233,308)
assert second=={True:2,False:22}
print('First landing on turn two, 22 nonqueen and 2 queen moves, PASS')
print('No immediate Qxf7 in either turn-four branch, PASS')

def upper(n):
    b = chess.Board()
    for uci in plan[:n]:
        b.turn = chess.BLACK
        assert b.is_legal(chess.Move.from_uci(uci))
        b.push_uci(uci)
    for sq in range(32):
        b.remove_piece_at(sq)
    b.clear_stack()
    b.castling_rights = 0
    return b

def entries(b):
    pairs = set()
    for sq in range(32):
        for kind in chess.PIECE_TYPES:
            if kind==chess.PAWN and sq<8:
                continue
            b.set_piece_at(sq,chess.Piece(kind,chess.WHITE))
            for m in b.generate_pseudo_legal_moves(from_mask=1<<sq,to_mask=high):
                t = m.to_square
                if b.piece_type_at(t)==chess.KING:
                    continue
                if kind==chess.KING and b.is_attacked_by(chess.BLACK,t):
                    continue
                pairs.add((kind,t))
            b.remove_piece_at(sq)
    return pairs

phases = {}
for n in (3,4,5,6):
    b=upper(n)
    pairs=entries(b)
    captures=sum(bool(b.piece_type_at(s)) for _,s in pairs)
    charged=sum(s in (chess.E6,chess.F7) and b.piece_type_at(s) is not None for _,s in pairs)
    row=(len(pairs)-captures,captures-charged,charged)
    if n<=4:
        assert row=={3:(63,21,6),4:(58,22,4)}[n]
        if n==3:
            omitted={chess.parse_square(t) for t in ('b6','g6','c5','e5','h5')}
            assert sum(s not in omitted and not b.piece_at(s) for _,s in pairs)==39
        if n==4:
            assert {chess.square_name(s) for _,s in pairs if b.piece_at(s)}=={'a7','b7','g7','h7','c6','d6','e6','f6'}
    else:
        assert len(pairs)==84 and captures==26
        phases['a8' if n==5 else 'c8']=(b,pairs)
    print('After Black turn',n,'geometric pairs',len(pairs),'captures',captures)

seen=set()
for line in (root/'logs'/'queen.log').read_text().splitlines():
    phase,entry,reply = line.split()[:3]
    b,pairs=phases[phase]
    target=chess.parse_square(entry[-2:])
    assert (chess.QUEEN,target) in pairs
    assert (b.piece_at(target) is not None)==('x' in entry)
    c=b.copy(stack=False)
    c.turn=chess.BLACK
    c.set_piece_at(target,chess.Piece(chess.QUEEN,chess.WHITE))
    reply=chess.Move.from_uci(reply.rstrip(',').replace('x',''))
    assert c.is_legal(reply) and reply.to_square==target
    assert (phase,target) not in seen
    seen.add((phase,target))
assert len(seen)==33
for phase,(_,pairs) in phases.items():
    targets={t for k,t in pairs if k==chess.QUEEN}
    assert len(targets)==20
    print(phase, "remaining queen targets", sorted(chess.square_name(t) for t in targets if (phase,t) not in seen))
print('Distinct queen entries with recapture, PASS',len(seen))

with (root/'search'/'sixth.pgn').open() as f:
    game=chess.pgn.read_game(f)
assert not game.errors
b=game.board()
landings=[]
for i,m in enumerate(game.mainline_moves(),1):
    assert not b.is_game_over(claim_draw=True) and b.is_legal(m)
    if b.turn==chess.WHITE and m.to_square>=32:
        landings.append(b.san(m))
    if i==16:
        alt=game.variation(0)
        for _ in range(14):
            alt=alt.variation(0)
        assert alt.variation(1).move==b.parse_san('Nxh5')
        assert b.piece_type_at(chess.A8)==chess.ROOK
        assert ('a8',chess.H5) in seen
    b.push(m)
assert b.is_checkmate() and b.result()==game.headers['Result']
assert landings==['Qh5','Qb5','Qb6','Qxb7','Qxb8+','Rxb8#']
print('Mate in the example on landing six, PASS',*landings)
