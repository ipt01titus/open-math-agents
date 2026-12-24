"""Reproduce the two Lean paths and the two shorter test games as PGN."""
from pathlib import Path
import ast
import re
import chess
import chess.pgn

root = Path(__file__).resolve().parent
proof = (root.parent / 'lean' / 'Sharpness.lean').read_text()
short = ast.literal_eval((root / 'limit.py').read_text().split('lines=',1)[1].split('for defender,',1)[0].strip())

def path(section, defender):
    code = proof.split('def '+section+' :',1)[1].split('\n\n',1)[0]
    data = code.split('| .'+chess.COLOR_NAMES[defender]+' =>',1)[1].split('| .',1)[0]
    for f,r,g,s in re.findall(r'mv (\d) (\d) (\d) (\d)',data):
        yield chess.Move(chess.square(int(f),int(r)),chess.square(int(g),int(s)))

def pgn(defender, moves, method):
    board = chess.Board()
    j = 0
    for i, word in enumerate(moves):
        m = board.parse_san(word) if isinstance(word, str) else word
        assert m in board.legal_moves and not board.is_game_over(claim_draw=True)
        assert board.is_capture(m) == (i >= len(moves) - 2)
        if board.turn == defender:
            if i == len(moves) - 2:
                assert board.is_check() and list(board.legal_moves) == [m]
            else:
                u = 'g1h3' if not j else 'b1a3' if j % 2 else 'a3b1'
                v = chess.Move.from_uci(u)
                if defender == chess.BLACK:
                    v = chess.Move(chess.square_mirror(v.from_square),chess.square_mirror(v.to_square))
                assert v == m
                j += 1
        elif i < len(moves) - 3:
            dst = m.to_square if defender else chess.square_mirror(m.to_square)
            assert chess.square_name(dst) not in 'c2 d2 e2 f2 g2 d3 f3'.split()
        board.push(m)
    assert board.is_checkmate() and board.turn == defender
    game = chess.pgn.Game.from_board(board)
    game.headers['Event'] = 'First capture study - '+method
    game.headers['Date'] = '2026.12.24'
    for side in [chess.WHITE,chess.BLACK]:
        game.headers[chess.COLOR_NAMES[side].title()] = 'Knight shuttle' if side == defender else 'Counterplay'
    list(game.mainline())[-3].comment = 'The only legal reply is the first capture.'
    print(game)
    print()

if __name__ == '__main__':
    if not __debug__: raise RuntimeError('Assertions must be enabled')
    for us in (chess.WHITE,chess.BLACK):
        moves = [m for name in ('path','reply','finish') for m in path(name,us)]
        pgn(us,moves,'Lean and python-chess')
    for us,words in zip((chess.WHITE,chess.BLACK),short):
        pgn(us,words.split(),'python-chess')
