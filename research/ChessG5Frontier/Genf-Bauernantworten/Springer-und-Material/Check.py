"""Recompute the move guarantees and the lower certificate from two independently checked move trees."""
import argparse
import csv
import hashlib
import io
import itertools
import re
import subprocess
from collections import Counter, defaultdict
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import chess
import chess.pgn

HERE = Path(__file__).resolve().parent
OLD = HERE.parent / 'Zugfolgen-402'
PREFIX = 'e4 e5 Qh5 c5 Qxe5+ Qe7 Qxe7+'.split()
SKIP = {'b2b4', 'f2f3', 'f2f4'}


def start(cap='f8e7'):
    b = chess.Board()
    for m in PREFIX:
        b.push_san(m)
    b.push_uci(cap)
    return b


def check_game():
    with (HERE/'Springer-Rueckkehr.pgn').open() as f:
        game = chess.pgn.read_game(f)
    assert not game.errors
    b = game.board()
    seen = set()
    for m in game.mainline_moves():
        key = (b.board_fen(), b.turn)
        assert not b.is_game_over() and key not in seen and b.is_legal(m)
        assert b.piece_type_at(m.from_square) == chess.KNIGHT
        seen.add(key)
        b.push(m)
    assert len(seen) == 100
    assert b.fen() == chess.Board().fen().replace(' 0 1', ' 100 51')
    assert b.can_claim_fifty_moves() and not b.is_game_over()
    assert b.is_repetition(2) and not b.is_repetition(3)


def read(folder, cap):
    d = defaultdict(lambda: defaultdict(dict))
    for line in (folder/(cap+'.txt')).read_text().splitlines():
        w, m, x, *items = line.split()
        assert items and x not in d[w][m]
        row = {z: int(s) for z, s in (entry.split('=') for entry in items)}
        assert len(row) == len(items)
        d[w][m][x] = row
    return d


def balance(d):
    return {w: {m: max(min(t.values()) for t in options.values())
                for m, options in responses.items()} for w, responses in d.items()}


def fifth(w):
    return {'b2b4': 'c5b4', 'b2b3': 'c5c4', 'f2f3': 'e7h4',
            'f2f4': 'e7h4', 'g2g3': 'e7f8'}.get(w, 'b8c6')


def before(w, x):
    b = start()
    for m in (w, fifth(w), x):
        b.push_uci(m)
    return b


def normalized(b):
    return ' '.join(b.fen().split()[:4]) + ' 0 1'


def paths(file):
    table = {}
    for line in file.read_text().splitlines():
        if line.startswith('  ⟨⟨'):
            members = re.findall(r'⟨u(\w{4}),u(\w{4}),u(\w{4})⟩', line)
            for w, x, z in members:
                assert w not in SKIP and (w, x) not in table
                table[w, x] = z, members[0]
    assert len(table) == 659
    for w in SKIP:
        b = start()
        b.push_uci(w)
        b.push_uci(fifth(w))
        for move in b.legal_moves:
            x = move.uci()
            if w == 'b2b4':
                if x in {'c1a3', 'c1b2', 'f2f3', 'f2f4'}:
                    z, head = 'b4b3', ('b2b3', x, 'c4b3')
                else:
                    z, head = fifth(x), (x, 'b2b4', 'c5b4')
            elif x == 'g2g3':
                z, head = 'h4e7', (x, w, 'f8e7')
            else:
                assert x in {'e1d1', 'e1e2'}
                z, head = 'b8c6', (x, w, 'e7h4')
            assert table[head[:2]] == (head[2], head)
            table[w, x] = z, head
    assert len(table) == 692
    return table


def lower(rows, path, bound, size, number):
    pairs = [tuple(s.split()) for s in path.read_text().splitlines()]
    assert len(set(pairs)) == len(pairs) == size
    used = set()
    for w, x in pairs:
        b = before(w, x)
        row = rows[w, x]
        assert set(row) == {m.uci() for m in b.legal_moves}
        reachable = set()
        for z, score in row.items():
            if bound is None or score <= bound:
                b.push_uci(z)
                reachable.add(b.board_fen())
                b.pop()
        assert reachable and used.isdisjoint(reachable)
        used.update(reachable)
    assert len(used) == number


def probe(binary, height, fs):
    task = subprocess.run([str(binary), 'W', str(height)], text=True, capture_output=True,
                          input=''.join(f+'\n' for f in fs), check=True)
    records = task.stderr if binary.name == 'Probe' else task.stdout
    assert [tuple(map(int, a.split())) for a in records.splitlines()] == list(enumerate([0]*len(fs)))
    return len(fs)


def verify_mates(cap, d):
    games = []
    for w, options in d.items():
        for m, choices in options.items():
            for x, replies in choices.items():
                for z, score in replies.items():
                    if score != 100:
                        continue
                    b = start(cap)
                    for u in (w, m, x, z):
                        b.push_uci(u)
                    mates = [move for move in b.legal_moves if b.san(move).endswith('#')]
                    assert mates
                    for move in mates:
                        b.push(move)
                        game = chess.pgn.Game.from_board(b)
                        game.headers['Event'] = 'White mate on move seven'
                        games.append(str(game))
                        b.pop()
    return games


def table_csv(rows, tables):
    text = io.StringIO()
    out = csv.writer(text, lineterminator='\n')
    out.writerow(['Nr_alt', 'Zuege_bis_Weiss_6_SAN', 'Alt', 'Wert_alt',
                  'Neu_402', 'Wert_402', 'Neu_417', 'Wert_417', 'Minimum_bei_freiem_Zug_6'])
    old = tables[0]
    renumber = {p: i for i, p in enumerate(sorted(set(h for z, h in old.values())), 1)}
    for w, x in sorted(rows):
        san = start().variation_san([chess.Move.from_uci(u) for u in (w, fifth(w), x)])
        b = before(w, x)
        line = [renumber[old[w, x][1]], san]
        for table in tables:
            z = table[w, x][0]
            line += [b.san(b.parse_uci(z)), rows[w, x][z]]
        out.writerow(line+[min(rows[w, x].values())])
    return text.getvalue()


def free_plan(d, scores):
    responses = sorted(set.union(*(set(a) for a in scores.values())))
    def adequate(combo):
        return all(min(a.get(i, 1000) for i in combo) <= 0 for a in scores.values())
    assert not any(adequate([i]) for i in responses)
    pairs = [pair for pair in itertools.combinations(responses, 2) if adequate(pair)]
    assert pairs == [('b8c6', 'e7f6'), ('b8c6', 'e7h4'), ('b8c6', 'g8f6')]
    exceptions = {w for w in scores if scores[w]['b8c6'] > 0}
    assert exceptions == {'b2b3', 'c2c3', 'b1a3', 'b1c3', 'f1b5'}
    text = io.StringIO()
    out = csv.writer(text, lineterminator='\n')
    out.writerow(['Weiss_5', 'Schwarz_5', 'Weiss_6', 'Schwarz_6', 'Wert_nach_Zug_7'])
    for w in sorted(d):
        m = 'g8f6' if w in exceptions else 'b8c6'
        assert scores[w][m] <= 0
        for x, options in sorted(d[w][m].items()):
            z = min(options, key=lambda a: (options[a], a))
            assert options[z] <= 0
            b = start()
            san = []
            for u in (w, m, x, z):
                san.append(b.san(b.parse_uci(u)))
                b.push_uci(u)
            out.writerow(san+[options[z]])
    return text.getvalue()


def verify(args):
    check_game()
    positions, games = set(), []
    for cap, count, value, wins in [('e8e7', 366192, 1, 3), ('g8e7', 375870, 1, 6),
                                    ('f8e7', 466348, 0, 0)]:
        d = read(args.folder, cap)
        scores = balance(d)
        assert sum(len(t) for a in d.values() for opts in a.values() for t in opts.values()) == count
        assert max(min(a.values()) for a in scores.values()) == value
        found = verify_mates(cap, d)
        assert len(found) == wins
        games.extend(found)
        b = start(cap)
        assert set(d) == {m.uci() for m in b.legal_moves}
        for w in d:
            b.push_uci(w)
            assert set(d[w]) == {m.uci() for m in b.legal_moves}
            for m in d[w]:
                b.push_uci(m)
                positions.add(normalized(b))
                b.pop()
            b.pop()
        print(cap, count, value, 'mate lines', len(found))
    assert len(positions) == 1823
    assert len([w for w in d if scores[w][fifth(w)] > 0]) == 6
    rows = {(w, x): zs for w in d for x, zs in d[w][fifth(w)].items()}
    assert Counter(min(options.values()) for options in rows.values()) == {0:556, -1:66, -2:48, 1:13, -3:9}
    lower(rows, args.base/'Disjoint.txt', None, 402, 11864)
    lower(rows, HERE/'Disjoint417.txt', 1, 417, 10412)
    tabs = [paths(args.base/'Data402.lean'), paths(HERE/'Rev402.lean'), paths(HERE/'Data417.lean')]
    combined = set()
    expect = [{-1:3, 0:449, 1:162, 2:32, 3:45, 6:1}, {-1:13, 0:484, 1:163, 2:32},
              {-2:1, -1:14, 0:511, 1:166}]
    for i, tab in enumerate(tabs):
        assert set(tab) == set(rows)
        heads = set(h for z, h in tab.values())
        assert len(heads) == [402,402,417][i]
        assert len({h[0] for h in heads}) == 24
        assert sum(tab[t][0] != tabs[0][t][0] for t in tab) == [0,46,78][i]
        assert Counter(rows[t][z] for t, (z, h) in tab.items()) == expect[i]
        fs, boards = set(), set()
        for (w, x), (z, h) in tab.items():
            b = before(w, x)
            b.push_uci(z)
            assert not b.is_game_over()
            boards.add(b.board_fen())
            fs.add(normalized(b))
        assert len(boards) == len(heads) and len(fs) == len(heads)+1
        if i:
            combined.update(fs)
        print('plan', i, 'representatives', len(heads), 'material', expect[i])
    assert len(combined) == 435
    result = {'Antworten.csv': table_csv(rows, tabs), 'Ausgleich.csv': free_plan(d, scores),
              'Mattvarianten.pgn': '\n\n'.join(games)+'\n'}
    for n, data in result.items():
        if args.export:
            (args.export/n).write_text(data)
        else:
            assert (HERE/n).read_text() == data
    equal = set()
    for line in list(csv.reader(io.StringIO(result['Ausgleich.csv'])))[1:]:
        b = start()
        for u in line[:4]:
            b.push_san(u)
        equal.add(normalized(b))
    assert len(equal) == 515
    for height, fs in [(5, sorted(positions)), (6, sorted(combined)), (6, sorted(equal))]:
        digest = hashlib.sha256(''.join(f+'\n' for f in fs).encode()).hexdigest()
        print(height, len(fs), digest, flush=True)
        assert digest in (HERE/'Search.txt').read_text()
        if args.engines:
            with ThreadPoolExecutor(args.jobs) as pool:
                for name in ['Probe', 'ProbeIndependent']:
                    parts = [pool.submit(probe, args.engines.resolve()/name, height, fs[i:i+10])
                             for i in range(0, len(fs), 10)]
                    assert sum(p.result() for p in parts) == len(fs)
                    print(name, len(fs), 'forced White mates', 0, flush=True)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions must be enabled')
    p = argparse.ArgumentParser()
    p.add_argument('folder', type=Path)
    p.add_argument('--base', type=Path, default=OLD)
    p.add_argument('--export', type=Path)
    p.add_argument('--engines', type=Path)
    p.add_argument('--jobs', type=int, default=4)
    verify(p.parse_args())
