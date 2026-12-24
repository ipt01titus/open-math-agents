"""Third capture after one particular continuation. Print two replayable games."""
import chess
import chess.pgn

def mirror(m):
    return chess.Move(chess.square_mirror(m.from_square),chess.square_mirror(m.to_square))

def games():
    words='Nh3 h5 Nc3 Rh6 e3 Rd6 Rb1 Rd5 Ra1 e6 Rb1 Bb4 Ra1 Qf6 Rb1 Qd4 Ra1 Nh6 Rb1 Ng4 Ra1 Nxe3 dxe3 Qxd1#'
    board=chess.Board()
    line=[board.push_san(word) for word in words.split()]
    for us in (chess.WHITE,chess.BLACK):
        # Reflect the ranks, swapping the colours, and shift the first quiet pair.
        ms=line if us else [mirror(line[k]) for t in range(0,20,2) for k in (t+1,t)] + [mirror(m) for m in line[-3:]]
        b=chess.Board()
        def side(m):
            return m if us else mirror(m)
        j=0
        for ply,m in enumerate(ms):
            assert not b.is_game_over(claim_draw=True)
            assert m in b.legal_moves
            assert b.is_capture(m)==(ply>=len(ms)-3)
            if b.turn==us:
                if ply==len(ms)-2:
                    assert side(m).uci()=='d2e3'
                    assert side(chess.Move.from_uci('f2e3')) in b.legal_moves
                else:
                    expected=['g1h3','b1c3','e2e3'][j] if j<3 else 'a1b1' if j%2 else 'b1a1'
                    assert side(m).uci()==expected
                    j+=1
            elif ply<len(ms)-3:
                assert side(m).to_square>=24
            b.push(m)
        assert b.turn==us and b.is_checkmate()
        game=chess.pgn.Game.from_board(b)
        game.headers['Event']='Test of the third capture'
        game.headers['Date']='2026.12.24'
        for color in (chess.WHITE,chess.BLACK):
            game.headers[chess.COLOR_NAMES[color].title()]='Two-capture policy' if color==us else 'Counterplay'
        moves=list(game.mainline())
        moves[-3].comment='First capture.'
        moves[-2].comment='Second capture. The d-pawn recapture follows the table. The f-pawn could also take.'
        moves[-1].comment='Third capture. The knight on the c-file is pinned.'
        yield game

if __name__=='__main__':
    if not __debug__: raise RuntimeError('Assertions must be enabled')
    for game in games():
        print(game)
        print()
