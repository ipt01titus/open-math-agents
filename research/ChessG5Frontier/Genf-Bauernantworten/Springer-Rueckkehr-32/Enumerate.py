"""Count shortest returns with delayed draw claims. Requires python-chess.
Generate legal edges locally, then enumerate the classified Black tracks.
The argument reducing the search to these tracks is in Klassifikation.md.
"""
from collections import Counter
from itertools import permutations, product, combinations
from math import factorial, prod
import chess


BLACK = ('b8a6', 'b8c6', 'g8f6', 'g8h6')
WHITE = ('b1a3', 'b1c3', 'g1f3', 'g1h3')


def play(b, uci):
    move = b.parse_uci(uci)
    assert b.piece_type_at(move.from_square) == chess.KNIGHT
    assert not b.is_capture(move)
    b.push(move)
    assert b.is_valid() and not b.is_check()
    assert b.castling_rights == chess.Board().castling_rights
    assert b.ep_square is None


def endpoints():
    # Black is about to leave its singleton while White is home.
    # Record every possible non-home layout and the move used.
    sources = {}
    for z in BLACK:
        b = chess.Board()
        b.turn = chess.BLACK
        play(b, z)
        b.turn = chess.BLACK
        dest = {}
        for m in list(b.legal_moves):
            if b.piece_type_at(m.from_square) != chess.KNIGHT:
                continue
            play(b, m.uci())
            layout = tuple(sorted(chess.square_name(s) for s in b.pieces(chess.KNIGHT, chess.BLACK)))
            if layout != ('b8', 'g8'):
                assert layout not in dest
                dest[layout] = m.uci()
            b.pop()
        sources[z] = dest
    return sources


def check_edges(sources, matrix):
    # Check every legal block boundary, including the first and final moves.
    for w, z in product(WHITE, BLACK):
        b = chess.Board()
        for u in (w, z, w[2:]+w[:2], z[2:]+z[:2]):
            play(b, u)
        assert b.board_fen() == chess.Board().board_fen() and b.turn == chess.WHITE
    for (a, z), layouts in matrix.items():
        for layout, w in product(layouts, WHITE):
            b = chess.Board()
            b.turn = chess.BLACK
            play(b, a)
            b.turn = chess.BLACK
            reverse = sources[z][layout]
            for u in (sources[a][layout], w, reverse[2:]+reverse[:2], w[2:]+w[:2]):
                play(b, u)
            target = chess.Board()
            target.turn = chess.BLACK
            play(target, z)
            assert b.board_fen() == target.board_fen() and b.turn == chess.BLACK


def count():
    sources = endpoints()
    matrix = {(a, z): sorted(set(sources[a]) & set(sources[z])) for a, z in product(BLACK, repeat=2)}
    for a in BLACK:
        print(a, [len(matrix[a, z]) for z in BLACK], sorted(sources[a]))
    check_edges(sources, matrix)
    assert all(len(matrix[a, z]) == 1 for a, z in permutations(BLACK, 2))
    assert all(n <= 2 for n in Counter(q for a in BLACK for q in sources[a]).values())
    words = sorted(set(permutations(BLACK*2)))
    totals = Counter()
    for word in words:
        options = [matrix[a, z] for a, z in zip(word, word[1:])]
        for steps in product(*options):
            most = max(Counter(steps).values())
            totals[most] += 1
    print('Words:', len(words))
    print('Black tracks by largest gap multiplicity:', sorted(totals.items()))
    # Second count using the adjacency expansion.
    d = [len(sources[z])-1 for z in BLACK]
    elementary = [sum(prod(c) for c in combinations(d, k)) for k in range(5)]
    terms = [v * factorial(8-k) // 2**(4-k) for k, v in enumerate(elementary)]
    print('Expansion:', terms)
    assert max(totals) == 3
    assert sum(terms) == sum(totals.values()) == 49320
    print('Total tours:', factorial(4)*sum(terms))
    print('Tours with no third visit:', factorial(4)*(totals[1]+totals[2]))
    print("Tours with no available claim:", factorial(4)*totals[1])


if __name__ == '__main__':
    count()
