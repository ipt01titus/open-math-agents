"""Find checked positions where either side can obtain an immediate repetition claim."""
import argparse
from collections import Counter
import io
import json
from pathlib import Path
import zipfile

import chess.pgn


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive", type=Path, help="Tal.zip from PGN Mentor")
    args = parser.parse_args()
    with zipfile.ZipFile(args.archive) as source:
        games = io.StringIO(source.read("Tal.pgn").decode("latin-1"))
    hits = []
    count = 0
    while (game := chess.pgn.read_game(games)) is not None:
        count += 1
        assert not game.errors
        board = game.board()
        visits = Counter([board._transposition_key()])
        doubled = False
        for ply, move in enumerate(game.mainline_moves(), 1):
            if board.is_zeroing(move):
                visits.clear()
                doubled = False
            board.push(move)
            key = board._transposition_key()
            visits[key] += 1
            doubled |= visits[key] >= 2
            if not doubled or not board.is_check():
                continue
            legal = list(board.legal_moves)
            if not 1 <= len(legal) <= 5 or not board.can_claim_threefold_repetition():
                continue
            for reply in legal:
                board.push(reply)
                can_claim = board.can_claim_threefold_repetition()
                board.pop()
                if not can_claim:
                    break
            else:
                hits.append(dict(game=count, ply=ply, white=game.headers["White"],
                                 black=game.headers["Black"], event=game.headers["Event"],
                                 date=game.headers["Date"], result=game.headers["Result"],
                                 replies=[board.san(r) for r in legal]))
    print(json.dumps(dict(games=count, matches=hits), indent=2))


if __name__ == "__main__":
    main()
