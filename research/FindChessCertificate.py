"""Look up a FEN in the published bare-king strategy graphs."""

import argparse
from pathlib import Path
import re
import sys


def parse_position(fen):
    fields = fen.split()
    if len(fields) not in (4, 6):
        raise ValueError("Supply the four position fields or all six FEN fields.")
    board, turn, castling, ep = fields[:4]
    if turn not in ("w", "b"):
        raise ValueError("The side to move must be w or b.")
    if castling != "-" or ep != "-":
        return None
    square_codes = []
    ranks = board.split("/")
    if len(ranks) != 8:
        raise ValueError("Expected eight ranks.")
    pieces = " KQRBNPkqrbnp"
    for rank in reversed(ranks):
        codes = []
        for symbol in rank:
            if symbol in "12345678":
                codes.extend([0] * int(symbol))
            elif symbol in pieces[1:]:
                codes.append(pieces.index(symbol))
            else:
                raise ValueError(f"Unknown piece symbol {symbol!r}")
        if len(codes) != 8:
            raise ValueError("Each rank must cover eight squares.")
        square_codes.extend(codes)
    word = sum(code << (4 * square) for square, code in enumerate(square_codes))
    return word, ("white" if turn == "w" else "black")


def lookup(fen, sources):
    key = parse_position(fen)
    if key is None:
        return
    word, turn = key
    declaration = re.compile(
        rf"^theorem (safe[0-9]+) : Safe \.white \(position {word:#x} \.{turn}\) :=",
        re.MULTILINE,
    )
    for family, namespace in [("ChessBareSafe", "ChessBareStrategy"),
                              ("ChessEarlierSafe", "ChessEarlierStrategy")]:
        for source in sorted(sources.glob(f"{family}[0-9]*.lean")):
            for match in declaration.finditer(source.read_text()):
                yield source.stem, f"{namespace}.{match[1]}"


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("fen", help="quoted FEN")
    parser.add_argument("--sources", type=Path, default=Path(__file__).resolve().parent)
    args = parser.parse_args()
    try:
        matches = list(lookup(args.fen, args.sources))
    except ValueError as error:
        parser.error(str(error))
    if not matches:
        print("No exact entry in the indexed strategy graphs.")
        sys.exit(1)
    for module, theorem in matches:
        print(f"import {module}\n#check {theorem}")
