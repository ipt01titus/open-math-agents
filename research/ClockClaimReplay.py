"""Time complete PGN replays with the same move generation and position keys in each mode."""
import argparse
from collections import Counter
import json
from pathlib import Path
import statistics
import time

import chess
import chess.pgn


def prepare(directory, ids):
    games = []
    seen = set()
    for key in ids.read_text().splitlines():
        with (directory / (key + ".pgn")).open() as stream:
            game = chess.pgn.read_game(stream)
        assert not game.errors
        moves = tuple(game.mainline_moves())
        initial = game.board().fen()
        if (initial, moves) in seen:
            continue
        seen.add((initial, moves))
        board = chess.Board(initial)
        answers = [(board.can_claim_draw(), board.is_fivefold_repetition())]
        for move in moves:
            board.push(move)
            answers.append((board.can_claim_draw(), board.is_fivefold_repetition()))
        games.append((initial, moves, answers))
    return games


def replay(games, mode):
    candidates = positions = 0
    for initial, moves, answers in games:
        board = chess.Board(initial)
        counts = Counter([board._transposition_key()])
        doubled = [False, False]
        for ply, expected in enumerate(answers):
            positions += 1
            clock = board.halfmove_clock
            current = counts[board._transposition_key()]
            claim = clock >= 100 or current >= 3
            five = current >= 5
            if not claim and (mode == "plain" or clock >= 7):
                if mode != "index" or clock >= 99 or doubled[not board.turn]:
                    for candidate in board.legal_moves:
                        candidates += 1
                        board.push(candidate)
                        claim = counts[board._transposition_key()] >= 2 or board.halfmove_clock >= 100
                        board.pop()
                        if claim:
                            break
            if (claim, five) != expected:
                raise ValueError((ply, mode, board.fen(), expected))
            if ply < len(moves):
                move = moves[ply]
                if board.is_zeroing(move):
                    counts.clear()
                    if mode == "index":
                        doubled = [False, False]
                board.push(move)
                k = board._transposition_key()
                counts[k] += 1
                if mode == "index" and counts[k] == 2:
                    doubled[board.turn] = True
    return positions, candidates


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("pgn_directory", type=Path)
    parser.add_argument("ids", type=Path)
    parser.add_argument("--rounds", default=5, type=int)
    args = parser.parse_args()
    games = prepare(args.pgn_directory, args.ids)
    modes = ["plain", "clock", "index"]
    timings = {m: [] for m in modes}
    candidates = {}
    for trial in range(args.rounds):
        for m in modes[trial % 3:] + modes[:trial % 3]:
            start = time.perf_counter()
            positions, candidates[m] = replay(games, m)
            timings[m].append(time.perf_counter() - start)
    print(json.dumps(dict(games=len(games), positions=positions,
                          candidates=candidates, seconds=timings,
                          median_seconds={m: statistics.median(v) for m, v in timings.items()}), indent=2))


if __name__ == "__main__":
    main()
