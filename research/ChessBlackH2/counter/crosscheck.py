"""Independent shallow check with python-chess, no cache or custom move generator."""
from pathlib import Path

import chess


def count(board, depth, limit):
    if not depth or limit == 1:
        return 1
    moves = list(board.legal_moves)
    if not moves:
        return 1
    if board.turn == chess.BLACK:
        # A plain sum with saturation. One ply from the horizon, count moves.
        if depth == 1:
            return min(limit, len(moves))
        total = 0
        for move in moves:
            board.push(move)
            total += count(board, depth - 1, limit - total)
            board.pop()
            if total == limit:
                break
        return total

    moves.sort(key=board.gives_check, reverse=True)
    for move in moves:
        board.push(move)
        limit = count(board, depth - 1, limit)
        board.pop()
        if limit == 1:
            break
    return limit


def check_terminals():
    white_mates = chess.Board()
    for uci in ("e2e4", "f7f6", "d2d4", "g7g5"):
        white_mates.push_uci(uci)
    assert count(white_mates, 2, 720) == 1
    white_mates.push_uci("d1h5")
    assert white_mates.is_checkmate()
    assert count(white_mates, 3, 720) == 1

    black_mates = chess.Board()
    for uci in ("f2f3", "e7e5", "g2g4", "d8h4"):
        black_mates.push_uci(uci)
    assert black_mates.is_checkmate()
    assert count(black_mates, 4, 720) == 1
    stalemate = chess.Board("k7/2Q5/2K5/8/8/8/8/8 b - - 0 1")
    assert stalemate.is_stalemate()
    assert count(stalemate, 3, 720) == 1


def main():
    check_terminals()
    board = chess.Board()
    first = sorted(m.uci() for m in board.legal_moves)
    values = []
    for uci in first:
        board.push_uci(uci)
        row = tuple(count(board, 2 * d - 1, 720) for d in (1, 2, 3))
        board.pop()
        print(uci, *row, flush=True)
        values.append(row)
    reference = Path(__file__).with_name("results.log").read_text().splitlines()
    rows = [line.split() for line in reference]
    assert [row[0] for row in rows] == first
    assert [tuple(min(720, int(x)) for x in row[1:4]) for row in rows] == values
    assert len(first) == 20
    assert tuple(map(min, zip(*values))) == (20, 314, 719)


if __name__ == "__main__":
    main()
