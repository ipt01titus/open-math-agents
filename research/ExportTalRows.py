"""Write the two ranked game graphs in the input format of RunTalRankedRows.lean."""
import argparse
import json
from pathlib import Path

import chess
import chess.pgn


def export(graph, initial, target):
    root = " ".join(initial.fen(en_passant="fen").split()[:4])
    positions = [root, *sorted(set(graph) - {root})]
    indices = {fen: index for index, fen in enumerate(positions)}
    with target.open("w") as out:
        for fen in positions:
            board = chess.Board(fen + " 0 1")
            if board.castling_rights:
                raise ValueError("This encoding requires all castling rights removed.")
            word = sum(" KQRBNPkqrbnp".index(pc.symbol()) << (4 * square)
                       for square, pc in board.piece_map().items())
            rank, moves = graph[fen]
            king = board.king(board.turn)
            row = [word, int(board.turn), 0 if board.ep_square is None else board.ep_square + 1,
                   rank, king, next(iter(board.checkers()), king)]
            for uci in moves:
                move = board.parse_uci(uci)
                board.push(move)
                child = " ".join(board.fen(en_passant="fen").split()[:4])
                board.pop()
                row.extend([move.from_square, move.to_square, move.promotion or 0, indices[child]])
            out.write(" ".join(map(str, row)) + "\n")
    print(f"{target.name}: {len(positions)} positions, root {root}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    folder = parser.parse_args().output
    folder.mkdir(parents=True, exist_ok=True)
    source = Path(__file__).resolve().parent
    records = json.loads((source / "TalTacticalCertificates.json").read_text())
    with (source / "TalKristiansenSource.pgn").open() as pgn:
        base = chess.pgn.read_game(pgn).end().board()
    base.pop()
    for title, field, line in [("F8","rook_capture",["f5f8","a8f8","g6f8"]),
                               ("C8","c8_capture",["f5c8"])]:
        board = base.copy()
        for move in line:
            board.push_uci(move)
        export(records[field], board, folder / f"{title}-rows.txt")
