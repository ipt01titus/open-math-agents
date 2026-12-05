"""Independently enumerate every nonempty six-ply history signature."""
from collections import Counter, defaultdict
import json
import chess


def main():
    board = chess.Board()
    paths = Counter()
    keys = defaultdict(set)
    boards = set()

    def walk(depth, previous):
        # A first repeated board takes at least four plies. A later pawn move
        # or capture leaves too few quiet plies for even one repeated class.
        if board.halfmove_clock + 5 - depth < 4:
            return
        current = board._transposition_key()
        prior = previous + (current,)
        if depth == 5:
            flags = frozenset(q for q,n in Counter(prior).items() if n >= 2)
            if flags:
                for m in board.legal_moves:
                    if board.is_zeroing(m):
                        continue
                    board.push(m)
                    state = (board._transposition_key(), board.halfmove_clock)
                    paths[len(flags)] += 1
                    keys[len(flags)].add((state,flags))
                    boards.add(state)
                    board.pop()
            return
        for m in board.legal_moves:
            zero = board.is_zeroing(m)
            board.push(m)
            walk(depth+1, () if zero else prior)
            board.pop()

    walk(0, ())
    print(json.dumps(dict(flagged_paths=paths,signature_counts={n:len(v) for n,v in keys.items()},
                          flagged_board_clock_pairs=len(boards)),indent=2))


if __name__ == '__main__':
    main()
