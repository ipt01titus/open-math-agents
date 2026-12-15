"""A shortest claim-free return with draw claims after all knight openings.
Dependency: python-chess. SAN output uses English piece letters.
"""
from collections import Counter
import chess


def key(board):
    return ' '.join(board.fen().split()[:4])


def repeat_after(board, move):
    board.push(move)
    valid = not board.is_game_over() and board.is_repetition(3)
    board.pop()
    return valid


def verify():
    path = ('b1a3 b8a6 a3b1 g8f6 b1a3 f6g8 a3b1 a6b4 '
            'b1c3 b4c6 c3b1 c6a5 b1c3 a5c6 c3b1 g8f6 '
            'g1f3 c6b8 f3g1 f6d5 g1f3 d5f6 f3g1 f6g4 '
            'g1h3 g4h6 h3g1 b8a6 g1h3 a6b8 h3g1 h6g8')
    b = chess.Board()
    root = key(b)
    visits = Counter([root])
    for u in path.split():
        move = b.parse_uci(u)
        assert b.piece_type_at(move.from_square) == chess.KNIGHT
        b.push(move)
        assert not b.is_game_over() and not b.can_claim_draw()
        assert b.castling_rights == chess.Board().castling_rights and b.ep_square is None
        visits[key(b)] += 1
    assert b.halfmove_clock == len(b.move_stack) == 32
    assert key(b) == root and b.is_repetition(2) and not b.is_repetition(3)
    assert not b.can_claim_draw()
    assert max(visits.values()) == 2
    print('UCI:', path)
    print('SAN:', chess.Board().variation_san(b.move_stack))
    print('After 16...Ng8:', b.fen())
    print('Visited positions by multiplicity:', dict(sorted(Counter(visits.values()).items())))
    print('No immediate or announced draw claim at any of the 33 prefixes.')
    for w in ('b1a3', 'b1c3', 'g1f3', 'g1h3'):
        b.push_uci(w)
        assert not b.is_game_over() and b.turn == chess.BLACK
        assert not b.is_repetition(3) and b.can_claim_threefold_repetition()
        assert not b.can_claim_fifty_moves()
        assert visits[key(b)] <= 1
        matches = [m.uci() for m in b.legal_moves if repeat_after(b, m)]
        assert matches == [w.translate(str.maketrans('13', '86'))]
        print('After', w, 'Black can announce', *matches)
        for z in ('b8a6', 'b8c6', 'g8f6', 'g8h6'):
            b.push_uci(z)
            assert not b.is_game_over() and b.turn == chess.WHITE
            assert b.is_repetition(3) == (z in matches)
            assert b.can_claim_threefold_repetition() and not b.can_claim_fifty_moves()
            back = w[2:] + w[:2]
            b.push_uci(back)
            assert visits[key(b)] == 2
            assert not b.is_game_over() and b.is_repetition(3)
            assert not b.can_claim_fifty_moves()
            print(' ', w, z, 'White can announce', back + (' or claim now' if z in matches else ''))
            b.pop()
            b.pop()
        b.pop()


if __name__ == '__main__':
    verify()
