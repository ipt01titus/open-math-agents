"""Reproduce the claim census using the IDs in MasterHistoryIds.txt and their Lichess Masters PGNs."""
import argparse
from collections import Counter
import json
from pathlib import Path
import statistics
import time

import chess
import chess.pgn


def load(directory, ids):
    seen = set()
    rows = []
    for game_id in ids.read_text().splitlines():
        with (directory / (game_id + ".pgn")).open() as stream:
            game = chess.pgn.read_game(stream)
        assert not game.errors
        fingerprint = (game.board().fen(), tuple(game.mainline_moves()))
        if fingerprint in seen:
            continue
        seen.add(fingerprint)
        board = game.board()
        counts = Counter([board._transposition_key()])
        for ply in range(len(fingerprint[1]) + 1):
            rows.append((game_id, game.headers["Result"], ply, board.copy(stack=False), counts.copy(),
                         (board.can_claim_draw(), board.is_fivefold_repetition())))
            if ply < len(fingerprint[1]):
                move = fingerprint[1][ply]
                if board.is_zeroing(move):
                    counts.clear()
                board.push(move)
                counts[board._transposition_key()] += 1
    return rows


def query(board, counts, mode):
    clock = board.halfmove_clock
    current = counts[board._transposition_key()]
    five = (mode != "clock" or clock >= 16) and current >= 5
    if mode == "clock" and clock < 7:
        return (False, five), 0
    if clock >= 100 or current >= 3:
        return (True, five), 0
    if mode == "counts" and clock < 99 and max(counts.values()) < 2:
        return (False, five), 0
    tested = 0
    for move in board.legal_moves:
        tested += 1
        board.push(move)
        hit = counts[board._transposition_key()] >= 2 or board.halfmove_clock >= 100
        board.pop()
        if hit:
            return (True, five), tested
    return (False, five), tested


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("pgn_directory", type=Path)
    parser.add_argument("ids", type=Path)
    parser.add_argument("--rounds", type=int, default=3)
    args = parser.parse_args()
    rows = load(args.pgn_directory, args.ids)
    winners = {"1-0": chess.WHITE, "0-1": chess.BLACK}
    misses = [(g, ply) for g, result, ply, b, _, ref in rows
              if ref[0] and result in winners and winners[result] != b.turn]
    data = dict(games=len({row[0] for row in rows}), snapshots=len(rows),
                clock_below_7=sum(b.halfmove_clock < 7 for _, _, _, b, _, _ in rows),
                clock_below_16=sum(b.halfmove_clock < 16 for _, _, _, b, _, _ in rows),
                claimable=sum(ref[0] for *_, ref in rows), fivefold=sum(ref[1] for *_, ref in rows),
                claimable_losing_player=misses)
    measurements = {m: [] for m in ("plain", "clock", "counts")}
    candidates = {}
    for trial in range(args.rounds):
        order = list(measurements)
        for mode in order[trial % 3:] + order[:trial % 3]:
            start = time.perf_counter()
            count = 0
            for g, _, ply, b, visits, ref in rows:
                value, tested = query(b, visits, mode)
                assert value == ref, (g, ply, mode, value, ref)
                count += tested
            measurements[mode].append(time.perf_counter() - start)
            candidates[mode] = count
    data["candidate_moves"] = candidates
    data["seconds"] = measurements
    data["median_seconds"] = {k: statistics.median(v) for k, v in measurements.items()}
    print(json.dumps(data, indent=2))


if __name__ == "__main__":
    main()
