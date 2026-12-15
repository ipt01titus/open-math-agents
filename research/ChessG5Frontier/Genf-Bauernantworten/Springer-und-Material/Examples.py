"""Replay the two exceptional seventh-move score changes using python-chess."""
import chess


def material(b):
    def total(color):
        return sum(weight * len(b.pieces(kind, color))
                   for kind, weight in enumerate((1, 3, 3, 5, 9), start=1))
    return total(chess.WHITE) - total(chess.BLACK)


def inspect(line):
    b = chess.Board()
    prefix = 'e4 e5 Qh5 c5 Qxe5+ Qe7 Qxe7+ Bxe7'
    for move in (prefix + ' ' + line).split():
        b.push_san(move)
    print(prefix, line)
    print(b.fen())
    raw, corrected, replies = {}, {}, {}
    for white in list(b.legal_moves):
        w = b.san(white)
        b.push(white)
        scores = {}
        for black in list(b.legal_moves):
            z = b.san(black)
            b.push(black)
            value = material(b)
            scores[z] = (value, -100 if b.is_checkmate() else 0 if b.is_stalemate() else value)
            b.pop()
        b.pop()
        assert scores
        raw[w] = min(v for v, _ in scores.values())
        corrected[w] = min(v for _, v in scores.values())
        replies[w] = sorted(z for z, (_, v) in scores.items() if v == corrected[w])
    assert [w for w in raw if raw[w] == max(raw.values())] == ['exd5']
    assert [w for w in corrected if corrected[w] == max(corrected.values())] == ['Bb5+']
    assert (raw['exd5'], corrected['exd5'], replies['exd5']) == (1, -100, ['Bh4#'])
    assert (raw['Bb5+'], corrected['Bb5+']) == (0, 0)
    assert replies['Bb5+'] == ['Bd7', 'Kd8', 'Kf8', 'Nc6', 'Nd7']
    print('White seventh move | material only | terminal-aware | minimizing replies')
    for w in ('exd5', 'Bb5+'):
        print(f"{w} | {raw[w]} | {corrected[w]} | {', '.join(replies[w])}")
    return b.fen()


if __name__ == '__main__':
    first = inspect('f4 d5 g4 Bxg4')
    second = inspect('g4 d5 f4 Bxg4')
    assert first == second
