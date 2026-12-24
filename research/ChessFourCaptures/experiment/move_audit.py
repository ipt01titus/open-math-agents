"""Cross-check every recorded opponent move list against python-chess."""
import chess
import struct
import sys

def compare(path):
    head = struct.Struct("=8QBBB")
    b = chess.Board(None)
    b.turn = chess.BLACK
    rights = [sum(1 << x for i, x in enumerate((0,7,56,63)) if mask >> i & 1)
              for mask in range(16)]
    records = moves = 0
    with open(path, 'rb') as stream:
        while raw := stream.read(head.size):
            (w, k, b.pawns, b.knights, b.bishops, b.rooks, b.queens,
             b.kings, ep, flags, n) = head.unpack(raw)
            b.occupied_co[True], b.occupied_co[False], b.occupied = w,k,w|k
            b.castling_rights = rights[flags]
            b.ep_square = ep-1 if ep else None
            expected = struct.unpack(f"={n}H", stream.read(n*2))
            actual = [m.from_square | (m.to_square << 6) | ((m.promotion or 0) << 12)
                      for m in b.generate_legal_moves()]
            if sorted(actual) != sorted(expected):
                raise ValueError((b.fen(), actual, expected))
            records += 1
            moves += n
    if not records:
        raise ValueError("Empty audit")
    print(f"{records} opponent move lists, {moves} legal moves, zero mismatches.")

if __name__ == '__main__':
    compare(sys.argv[1])
