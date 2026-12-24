"""Replay the previous trap, then test two changed lines and a double attack."""
from pathlib import Path
import chess as C
import chess.pgn
import json
from opening import LOCAL, MAIN, local, uci
from audit import mirror_move
from f2 import _next

if not __debug__:
    raise RuntimeError("Enable assertion checking")
DIR = Path(__file__).parent
cert = json.loads((DIR/'cert.json').read_text())
handoff = json.loads((DIR/'roots.json').read_text())
old = DIR/'../../ChessTwoCaptures/experiment/third.pgn'

def regression(us,source):
    original=C.pgn.read_game(source)
    q=C.Board()
    attack=[]
    taken=0
    for m in original.mainline_moves():
        assert q.is_legal(m)
        if q.turn != us:
            attack.append(m if us else mirror_move(m))
        taken += q.is_capture(m)
        q.push(m)
    assert taken==3 and q.is_checkmate() and q.turn==us
    # Use the same hostile moves through Nxe3, mirrored if necessary.
    # The queen now replies from d2. Take it on e3 instead of d1.
    assert attack[-1].uci()=='d4d1'
    attack[-1]=uci('d4e3')
    q=C.Board()
    stage=3
    j=0
    game=C.pgn.Game()
    node=game
    def push(m,note=''):
        nonlocal node
        real=m if us else mirror_move(m)
        assert not q.is_game_over(claim_draw=True)
        assert q.is_legal(real)
        node=node.add_variation(real)
        node.comment=note
        q.push(real)
    if us:
        push(uci(MAIN[0]))
        j=1
    for m in attack:
        p=q if us else q.mirror()
        assert p.turn==C.BLACK
        k=str(stage)+local(p)
        cap=p.is_capture(m)
        enters=bool((LOCAL>>m.to_square)&1)
        if j<5:
            assert not enters and not cap
            seq=MAIN[j]
            j+=1
        else:
            policy=cert[k]
            seq=policy['replies'][C.square_name(m.to_square)] if enters else policy['quiet']
        stage-=cap
        push(m, "First capture." if stage==2 and cap else "")
        if not stage:
            assert q.is_check() and not q.is_checkmate()
            assert len(list(q.legal_moves))==4
            node.comment="Third capture. Check with four legal replies."
            push(uci(seq),"One witness that the third capture was not mate.")
            break
        r=uci(seq)
        stage-=(q if us else q.mirror()).is_capture(r)
        push(r,"Second capture by the queen." if stage==1 else "")
    assert stage==0
    game.headers['Event']='Third capture with the changed defence'
    game.headers['Date']='2026.12.24'
    game.headers['White' if us else 'Black']='Three-capture policy'
    game.headers['Black' if us else 'White']='Counterplay'
    return game

def early():
    p=C.Board()
    captures=0
    for j,s in enumerate('e4 Nc6 Bc4 d6 Qh5 e6 Qxf7+ Kxf7 Nf3 Ke8 O-O Qe7 Re1 g6'.split()):
        assert not p.is_game_over(claim_draw=True)
        m=p.parse_san(s)
        if not p.turn:
            q=p.mirror()
            if j==5:
                assert len(q.attackers(C.BLACK,C.F2))==2
            expect={1:'b1c3',3:'d2d3',5:'e2e3',7:'e1f2'}
            r=expect[j] if j in expect else _next(local(q))
            assert mirror_move(m).uci()==r
        captures+=p.is_capture(m)
        p.push(m)
    assert captures==2 and '1'+local(p.mirror()) in handoff
    g=C.pgn.Game.from_board(p)
    g.headers['Date']='2026.12.24'
    g.headers['Event']='Double attack on f7'
    g.headers['Black']='Three-capture policy'
    nodes=list(g.mainline())
    nodes[5].comment='Both bishop and queen attacked f7. The pawn interrupts the diagonal.'
    nodes[-1].comment='The one-capture defence now applies.'
    return g

if __name__=='__main__':
    with old.open() as source:
        for us in (C.WHITE,C.BLACK):
            print(regression(us,source),end='\n\n')
    print(early())
