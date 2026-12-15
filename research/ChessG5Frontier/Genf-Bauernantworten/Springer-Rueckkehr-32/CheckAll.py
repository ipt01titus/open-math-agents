"""Replay every counted route and test every prefix, including unplayed claims.
Requires python-chess. Board keys use all four FEN position fields.
The clock and repetition history are accounted for separately.
"""
import chess
from collections import Counter
from itertools import permutations, product
from Enumerate import WHITE, BLACK, endpoints


def key(board):
    return ' '.join(board.fen().split()[:4])


def back(m):
    return m[2:]+m[:2]


def check():
    # Integer indices avoid hashing a board for each of the 38 million steps.
    labels = {}
    def idx(fen):
        if fen not in labels:
            labels[fen] = len(labels)
        return labels[fen]

    def position(white, black, turn):
        b = chess.Board()
        for square in list(b.pieces(chess.KNIGHT, chess.WHITE)) + list(b.pieces(chess.KNIGHT, chess.BLACK)):
            b.remove_piece_at(square)
        for squares, color in [(white, chess.WHITE), (black, chess.BLACK)]:
            for square in squares:
                s = chess.parse_square(square)
                assert b.piece_at(s) is None
                b.set_piece_at(s, chess.Piece(chess.KNIGHT, color))
        b.turn = turn
        assert b.is_valid() and not b.is_check()
        return b

    home_w, home_b = ('b1','g1'), ('b8','g8')
    def singleton(m, home):
        return tuple(sorted(m[2:] if q == m[:2] else q for q in home))

    w = {m: singleton(m, home_w) for m in WHITE}
    b = {m: singleton(m, home_b) for m in BLACK}
    source = endpoints()
    gaps = set().union(*(s.keys() for s in source.values()))
    pairs = {(x,y): sorted(set(source[x]) & set(source[y])) for x,y in product(BLACK,repeat=2)}
    even = gaps | {home_b}
    nodes = {}
    for layout in even:
        nodes[home_w,layout,True] = position(home_w,layout,True)
        for x in w.values():
            nodes[x,layout,False] = position(x,layout,False)
    for layout in b.values():
        nodes[home_w,layout,False] = position(home_w,layout,False)
        for x in w.values():
            nodes[x,layout,True] = position(x,layout,True)
    at = {k:idx(key(p)) for k,p in nodes.items()}
    assert len(set(at.values())) == len(nodes)
    moves = [{} for _ in nodes]
    claim = [0 for _ in nodes]
    for k,p in nodes.items():
        i = at[k]
        claim[i] = 1 << i
        for m in list(p.legal_moves):
            p.push(m)
            j = labels.get(key(p))
            if j is not None:
                claim[i] |= 1 << j
                moves[i][m.uci()] = j
            p.pop()
    root = at[home_w,home_b,True]
    assert key(nodes[home_w,home_b,True]) == key(chess.Board())
    blocks = {}
    for x,z,prev,nxt in product(WHITE,BLACK,even,even):
        if prev != home_b and prev not in source[z]: continue
        if nxt != home_b and nxt not in source[z]: continue
        start = at[home_w,prev,True]
        track = (at[w[x],prev,False], at[w[x],b[z],True], at[home_w,b[z],False], at[home_w,nxt,True])
        sequence = (x,z if prev == home_b else back(source[z][prev]),
                    back(x),back(z) if nxt == home_b else source[z][nxt])
        i = start
        for u,j in zip(sequence,track):
            assert moves[i][u] == j
            i = j
        blocks[x,z,prev,nxt] = track

    # Check all branches of move 17. The bit set 'twice' records the
    # positions already seen at least twice as of the current prefix.
    after = []
    for x in WHITE:
        i = moves[root][x]
        row = tuple(moves[i][z] for z in BLACK)
        after.append((i,row,tuple(moves[j][back(x)] for j in row)))
    flags = [1 << i for i in range(len(nodes))]
    counts = Counter()
    codes = {m:i for i,m in enumerate(BLACK)}
    assignments = list(permutations(WHITE))
    for word in sorted(set(permutations(BLACK*2))):
        options = [pairs[u,v] for u,v in zip(word,word[1:])]
        for steps in product(*options):
            steps = (home_b,)+steps+(home_b,)
            parts = [[blocks[x,z,steps[i],steps[i+1]] for x in WHITE] for i,z in enumerate(word)]
            for perm in assignments:
                route = [parts[i][WHITE.index(perm[codes[z]])] for i,z in enumerate(word)]
                seen,twice,three,four = flags[root],0,0,0
                can = 0
                for block in route:
                    for i in block:
                        bit = flags[i]
                        can |= claim[i] & twice
                        assert not four & bit
                        four |= three & bit
                        three |= twice & bit
                        twice |= seen & bit
                        seen |= bit
                assert i == root and not three & flags[root] and not (claim[root] ^ flags[root]) & twice
                # A position is never its own legal successor. As White's
                # first knight position has at most one previous visit,
                # it cannot itself terminate the game or give a current claim.
                for k,(i,row,returns) in enumerate(after):
                    assert not twice & flags[i]
                    assert flags[row[perm.index(WHITE[k])]] & twice
                    for j,r in zip(row,returns):
                        assert not flags[j] & four
                        assert flags[r] & twice
                counts[bool(three),bool(can)] += 1
    print('Distinct positions in the prefix graph:',len(nodes))
    for (third,legal),n in sorted(counts.items()):
        print('Actual third visit:',third,'Claim available, including by announcement:',legal,'Routes:',n)
    print('Total:',sum(counts.values()))
    assert counts == {(False,False):107712,(False,True):891072,(True,True):184896}


if __name__ == '__main__':
    check()
