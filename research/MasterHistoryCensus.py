"""Measure memory on a corpus of master PGNs, with one entry per distinct full move sequence."""
from collections import Counter
import argparse
import io
import json
from pathlib import Path
import urllib.request
import chess
import chess.pgn


def analyse(game_id, game):
    board = game.board()
    moves = list(game.mainline_moves())
    prior = Counter()
    row = Counter()
    examples = []
    for ply in range(len(moves) + 1):
        key = board._transposition_key()
        old = sum(prior.values())
        heavy = {k for k, count in prior.items() if count >= 2}
        five = prior[key] >= 4
        kept = 2 * len(heavy) + (2 if five else 0)
        row.update(positions=1, old_entries=old, retained_entries=kept,
                   old_nonempty=int(old > 0), empty_signature=int(kept == 0),
                   remembered_positions=int(bool(heavy)), current_third_or_later=int(prior[key] >= 2),
                   current_fifth_or_later=int(five))
        row['peak_old'] = max(row['peak_old'], old)
        row['peak_retained'] = max(row['peak_retained'], kept)
        if prior[key] >= 2:
            examples.append(ply)
        if ply < len(moves):
            move = moves[ply]
            zeroing = board.is_zeroing(move)
            board.push(move)
            if zeroing:
                prior.clear()
            else:
                prior[key] += 1
    return dict(id=game_id, white=game.headers.get('White'), black=game.headers.get('Black'),
                result=game.headers.get('Result'), plies=len(moves), **row,
                repeated_current_plies=examples)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('pgn_directory', type=Path)
    parser.add_argument('ids', type=Path, help='one Lichess Masters ID per line')
    parser.add_argument('--download-missing', action='store_true')
    args = parser.parse_args()
    args.pgn_directory.mkdir(parents=True, exist_ok=True)
    ids = args.ids.read_text().splitlines()
    games, seen = [], set()
    for game_id in ids:
        path = args.pgn_directory / (game_id + '.pgn')
        if not path.exists() and args.download_missing:
            url = 'https://explorer.lichess.ovh/masters/pgn/' + game_id
            req = urllib.request.Request(url, headers={'User-Agent':'Chess repetition research'})
            with urllib.request.urlopen(req, timeout=20) as res:
                path.write_bytes(res.read())
        g = chess.pgn.read_game(io.StringIO(path.read_text()))
        assert g and not g.errors
        fingerprint = (g.board().fen(), tuple(m.uci() for m in g.mainline_moves()))
        if fingerprint not in seen:
            games.append(analyse(game_id,g))
            seen.add(fingerprint)
    counts = {k:sum(r[k] for r in games) for k in ('positions','old_entries','retained_entries',
              'old_nonempty','empty_signature','remembered_positions','current_third_or_later','current_fifth_or_later')}
    print(json.dumps(dict(records=len(ids),games=len(games),counts=counts,
          games_with_repetition=sum(r['remembered_positions']>0 for r in games),detail=games),indent=2))


if __name__ == '__main__':
    main()
