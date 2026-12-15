"""Reproduce the two legal histories and the one-reply coverage census."""
from pathlib import Path
from collections import Counter, defaultdict
import json
import chess
import chess.pgn

base = Path(__file__).resolve().parent
if not __debug__:
    raise RuntimeError("Enable assertions to verify the evidence")

def histories():
    with (base / 'Vergleich.pgn').open(encoding='utf-8') as stream:
        games = [chess.pgn.read_game(stream) for i in range(2)]
        assert chess.pgn.read_game(stream) is None
    lines = []
    outcomes = []
    for index, game in enumerate(games):
        assert game and not game.errors
        b = chess.Board()
        line = list(game.mainline_moves())
        assert len(line) == 189
        lines.append(line)
        seen = set()
        for m in line[:-1]:
            key = b.board_fen(), b.turn, b.castling_rights
            assert key not in seen
            seen.add(key)
            assert m in b.legal_moves and not b.is_game_over()
            b.push(m)
        assert not b.is_game_over()
        assert (b.board_fen(),b.turn,b.castling_rights) not in seen
        assert b.fen() == '8/8/8/8/3Q4/5k2/6R1/4K2R w '+('K' if index == 0 else '-')+' - 99 95'
        assert b.can_claim_fifty_moves()
        mate, draws = [], Counter()
        for move in list(b.legal_moves):
            san = b.san(move)
            b.push(move)
            assert b.halfmove_clock == 100
            if b.is_checkmate():
                mate.append(san)
            elif b.is_stalemate():
                draws['stalemate'] += 1
            else:
                assert b.can_claim_fifty_moves()
                draws['claim'] += 1
            b.pop()
        assert mate == (['O-O#'] if not index else [])
        assert sum(draws.values()) == 53
        outcomes.append(dict(fen=b.fen(), legal=b.legal_moves.count(), mates=mate, draws=dict(draws)))
        # Every prefix admits a legal continuation to mate, ruling out dead
        # positions. For the second example the players can decline their claims.
        c = b.copy()
        for san in (['O-O#'] if not index else ['Qh8','Kxg2','Qh3#']):
            assert not c.is_game_over()
            c.push_san(san)
        assert c.is_checkmate()
        b.push(line[-1])
        assert (b.is_checkmate() and game.headers['Result']=='1-0') if not index else (
            b.is_fifty_moves() and game.headers['Result']=='1/2-1/2')
    assert lines[0][6:-1] == lines[1][6:-1]
    return outcomes

def census():
    b=chess.Board()
    for san in 'e4 e5 Qh5 c5 Qxe5+ Qe7 Qxe7+'.split():
        assert not b.is_game_over()
        b.push_san(san)
    assert {m.uci() for m in b.legal_moves} == {'e8e7','f8e7','g8e7'}
    placed=defaultdict(list)
    inputs=defaultdict(dict)
    counts=Counter()
    for take in sorted(b.legal_moves, key=str):
        b.push(take)
        assert b.legal_moves.count()==27
        for white in sorted(b.legal_moves,key=str):
            san=b.san(white)
            b.push(white)
            assert not b.is_game_over()
            for reply in list(b.legal_moves):
                b.push(reply)
                assert not b.is_game_over()
                placed[b.board_fen()].append((str(take),str(white),str(reply)))
                counts[str(take)] += 1
                if reply == chess.Move(chess.E7,take.from_square):
                    inputs[san][str(take)] = b.fen(en_passant='fen')
                b.pop()
            b.pop()
        b.pop()
    assert counts=={'e8e7':589,'f8e7':671,'g8e7':590}
    assert Counter(map(len,placed.values())) == {1:1769,3:27}
    for group in placed.values():
        if len(group) > 1:
            assert {r for r,w,m in group} == set(counts)
            assert len({w for r,w,m in group}) == 1
            assert all(m=='e7'+r[:2] for r,w,m in group)
    assert len(inputs)==27
    for row in inputs.values():
        assert set(row)==set(counts)
        assert row['f8e7']==row['g8e7']
        a=chess.Board(row['f8e7'])
        assert a.has_kingside_castling_rights(False) and a.has_queenside_castling_rights(False)
        a.castling_rights &= ~chess.BB_RANK_8
        assert a.fen(en_passant='fen')==row['e8e7']
    return dict(replies=counts, boards=len(placed), histories=sum(counts.values()), rows=inputs)

result={'comparison':histories(),'trade':census()}
if __name__ == '__main__':
    expected=json.loads((base/'Ergebnisse.json').read_text())
    assert result==expected
    print('Verified two 188-ply histories, both outcomes at move 95 and all 1,850 fifth replies.')
