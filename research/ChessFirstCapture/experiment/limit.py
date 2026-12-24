"""The fixed shuttle cannot be extended through a second capture."""
import chess
if not __debug__: raise RuntimeError('Assertions must be enabled')
lines=[
  'Nh3 e5 Na3 Qg5 Nb1 Qe3 Na3 Nc6 Nb1 Nb4 Na3 Nf6 Nb1 Nh5 Na3 Nf4 Nb1 Nbd3+ cxd3 Nxd3#',
  'e4 Nh6 Qg4 Na6 Qe6 Nb8 Nc3 Na6 Nb5 Nb8 Nf3 Na6 Nh4 Nb8 Nf5 Na6 Nbd6+ cxd6 Nxd6#'
]
for defender,line in zip([chess.WHITE,chess.BLACK],lines):
    b=chess.Board()
    moves=line.split()
    defense=0
    for i,token in enumerate(moves):
        m=b.parse_san(token)
        assert b.san(m)==token
        assert not b.is_game_over(claim_draw=True)
        assert b.is_capture(m)==(i>=len(moves)-2)
        if b.turn==defender:
            if b.is_check():
                assert i==len(moves)-2 and list(b.legal_moves)==[m]
            else:
                uci='g1h3' if defense==0 else 'b1a3' if defense%2 else 'a3b1'
                cycle=chess.Move.from_uci(uci)
                if defender==chess.BLACK:
                    cycle=chess.Move(chess.square_mirror(cycle.from_square),chess.square_mirror(cycle.to_square))
                assert m==cycle
                defense+=1
        b.push(m)
    assert b.is_checkmate() and b.turn==defender
    assert b.is_pinned(defender,chess.E2 if defender==chess.WHITE else chess.E7)
    print(chess.COLOR_NAMES[defender],chess.Board().variation_san(b.move_stack))
    print('captures at plies',len(moves)-1,'and',len(moves),b.fen())
