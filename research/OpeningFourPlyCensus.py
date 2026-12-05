"""Enumerate four plies from standard chess. Dependency: python-chess. Writes JSON to stdout."""
import collections
import json
import chess


def census():
    board = chess.Board()
    starting_pieces = board.board_fen()
    start = board._transposition_key()
    by_clock = set()
    raw_clock = set()
    positions = set()
    counts = collections.Counter()
    for first in list(board.legal_moves):
        board.push(first)
        for second in list(board.legal_moves):
            board.push(second)
            for third in list(board.legal_moves):
                board.push(third)
                for fourth in list(board.legal_moves):
                    board.push(fourth)
                    key = board._transposition_key()
                    positions.add(key)
                    by_clock.add((key, board.halfmove_clock))
                    raw_clock.add((key, board.ep_square, board.halfmove_clock))
                    counts['four_ply_paths'] += 1
                    fifth = list(board.legal_moves)
                    counts['five_ply_paths'] += len(fifth)
                    if board.ep_square is not None:
                        counts['marked_paths'] += 1
                        from_rules = any(m.to_square == board.ep_square and
                                         board.piece_type_at(m.from_square) == chess.PAWN for m in fifth)
                        assert from_rules == board.has_legal_en_passant()
                        counts['usable_marked_paths'] += int(from_rules)
                    restored = board.board_fen() == starting_pieces
                    assert restored == (key == start)
                    if restored:
                        counts['four_ply_returns'] += 1
                        counts['fifth_after_return'] += len(fifth)
                        counts['quiet_fifth_after_return'] += sum(not board.is_zeroing(m) for m in fifth)
                    board.pop()
                board.pop()
            board.pop()
        board.pop()
    return dict(python_chess=chess.__version__, distinct_positions=len(positions),
                distinct_positions_with_clock=len(by_clock), raw_ep_with_clock=len(raw_clock), **counts)


if __name__ == '__main__':
    print(json.dumps(census(), indent=2))
