"""Independent exact five-ply census, using the chess module 1.11.2."""
from collections import Counter
import json
import struct
import chess


def packed(board):
    fields = board._transposition_key()
    return struct.pack('>8Q?Qb', *fields[:-1], -1 if fields[-1] is None else fields[-1])


def main():
    board = chess.Board()
    start = packed(board)
    masks = {}
    exceptional = Counter()
    ordinary_paths = 0

    def visit(depth, past):
        nonlocal ordinary_paths
        key = packed(board)
        if depth == 5:
            flag = len(set(past)) != len(past) and board.halfmove_clock != 0
            offset = 8 if flag else 0
            masks[key] = masks.get(key, 0) | 1 << (board.halfmove_clock + offset)
            if flag:
                assert past.count(start) == 2 and len(set(past)) == 4 and key != start
                assert board.halfmove_clock == 5
                exceptional[board.fen()] += 1
            else:
                ordinary_paths += 1
            return
        ancestors = past + (key,)
        for move in board.legal_moves:
            board.push(move)
            visit(depth + 1, ancestors)
            board.pop()

    visit(0, ())
    count = lambda x: bin(x).count('1')
    ordinary = sum(count(m & 255) for m in masks.values())
    guarded = sum(count(m >> 8) for m in masks.values())
    print(json.dumps(dict(paths=ordinary_paths + sum(exceptional.values()), boards=len(masks),
                          board_clock=sum(count((m & 255) | m >> 8) for m in masks.values()),
                          ordinary=ordinary, guarded_paths=sum(exceptional.values()),
                          guarded_keys=guarded, sufficient_keys=ordinary + guarded,
                          exceptions=exceptional), indent=2))


if __name__ == '__main__':
    main()
