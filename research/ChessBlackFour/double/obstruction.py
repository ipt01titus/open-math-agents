"""Real chess obstruction to the fixed waiting setup with direct replies only."""
import chess
import chess.pgn
from pathlib import Path
import sys
if not __debug__:
    raise RuntimeError("Enable assertions")
base=Path(sys.argv[1]) if len(sys.argv)>1 else Path("../../ChessFourCaptures/experiment")
rows={s:q for n,z,s,q,*rest in map(str.split,(base/"local.txt").read_text().splitlines()) if n=="4" and z=="7effff"}
def mirror(m):
    return chess.Move(chess.square_mirror(m.from_square),chess.square_mirror(m.to_square))
def replay(d,wait,first):
    board=chess.Board()
    attack="Nf6 Nh5 Nf4 Nd5 Nb4 N8c6 Nd4".split()
    if not d:attack=["a6"]+attack
    if wait:attack.append("h5")
    attack += [first+"+","Nxc2+"]
    plan="b1c3 d2d3 c1e3 d1c1 g1f3".split()
    mask=0x7effff
    count=0
    while attack:
        p=board if d else board.mirror()
        assert not board.is_game_over(claim_draw=True)
        if p.turn:
            if plan:m=chess.Move.from_uci(plan.pop(0))
            elif count==1:
                assert p.is_check()
                m=p.parse_san("Qxc2")
                assert list(p.generate_legal_captures())==[m]
            else:
                assert count==0
                layout="".join(p.piece_at(i).symbol() if p.occupied_co[chess.WHITE]>>i&1 else "." for i in range(24))
                m=chess.Move.from_uci(rows[layout])
                assert m.uci() in ("g1h1","h1g1")
        else:
            m=p.parse_san(attack.pop(0))
            if len(attack)>=2:
                assert not p.is_capture(m) and not (mask >> m.to_square & 1)
            else:
                assert p.is_capture(m) and m.to_square==chess.C2
        if not d:m=mirror(m)
        assert board.is_legal(m)
        count+=int(board.is_capture(m))
        board.push(m)
    p=board if d else board.mirror()
    assert count==3 and p.is_check() and not p.is_game_over(claim_draw=True)
    assert not list(p.generate_legal_captures())
    replies=sorted(p.san(m) for m in p.legal_moves)
    assert replies==["Kd1","Kd2"],replies
    game=chess.pgn.Game.from_board(board)
    game.headers["Event"]="Two knights prevent the second direct capture"
    game.headers["White"]="Defender" if d else "Attacker"
    game.headers["Black"]="Attacker" if d else "Defender"
    return game
for d in [True,False]:
    for wait in [False,True]:
        for first in ["Nbxc2","Ndxc2"]:
            print(replay(d,wait,first))
            print()
