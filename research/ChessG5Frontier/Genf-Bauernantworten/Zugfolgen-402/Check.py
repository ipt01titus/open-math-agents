"""Reproduce the two lower bounds and check the position list. Requires python-chess."""
from collections import Counter, defaultdict
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import argparse
import csv
import hashlib
import io
import re
import subprocess
import chess

HERE = Path(__file__).resolve().parent
SKIP = {'b2b4', 'f2f3', 'f2f4'}
SPECIAL = {'c1a3', 'c1b2', 'f2f3', 'f2f4'}


def start(capture='Bxe7'):
    b = chess.Board()
    for m in 'e4 e5 Qh5 c5 Qxe5+ Qe7 Qxe7+'.split():
        assert not b.is_game_over()
        b.push_san(m)
    assert {b.san(m) for m in b.legal_moves} == {'Kxe7', 'Bxe7', 'Nxe7'}
    b.push_san(capture)
    assert b.legal_moves.count() == 27
    return b


def fifth(w):
    return {'b2b4': 'c5b4', 'b2b3': 'c5c4', 'f2f3': 'e7h4',
            'f2f4': 'e7h4', 'g2g3': 'e7f8'}.get(w, 'b8c6')


def before_six(w):
    b = start()
    b.push_uci(w)
    b.push_uci(fifth(w))
    return b


def board_key(b):
    # Side to move is always White after the sixth Black move.
    return (b.pawns, b.knights, b.bishops, b.rooks, b.queens, b.kings, b.occupied_co[chess.WHITE])


def row_lower(capture):
    """For each w and m, require at least one x blocking all transfers to another w."""
    b = start(capture)
    owners = {}
    seen = defaultdict(dict)
    histories = 0
    for w in list(b.legal_moves):
        row = b.san(w)
        b.push(w)
        assert any(b.legal_moves)
        for m in list(b.legal_moves):
            answer = b.san(m)
            b.push(m)
            assert any(b.legal_moves)
            options = []
            for x in list(b.legal_moves):
                b.push(x)
                boards = []
                for z in list(b.legal_moves):
                    b.push(z)
                    p = board_key(b)
                    if owners.setdefault(p, row) != row:
                        owners[p] = None
                    boards.append(p)
                    histories += 1
                    b.pop()
                assert boards
                options.append(boards)
                b.pop()
            seen[row][answer] = options
            b.pop()
        b.pop()
    possible = sorted((w, m) for w, answers in seen.items() for m, options in answers.items()
                      if all(any(owners[p] is None for p in boards) for boards in options))
    return sum(map(len, seen.values())), histories, len(owners), possible


def separate():
    """Verify the supplied lower certificate without relying on the chosen sixth replies."""
    pairs = [tuple(line.split()) for line in (HERE/'Disjoint.txt').read_text().splitlines()]
    assert len(set(pairs)) == len(pairs) == 402
    seen = set()
    for w, x in pairs:
        b = before_six(w)
        b.push_uci(x)
        assert not b.is_game_over()
        options = set()
        for z in list(b.legal_moves):
            b.push(z)
            options.add(board_key(b))
            b.pop()
        assert options and options.isdisjoint(seen)
        seen.update(options)
    assert len(seen) == 11864


def read_table():
    paths = {}
    for line in (HERE/'Data402.lean').read_text().splitlines():
        if not line.startswith('  ⟨⟨'):
            continue
        members = re.findall(r'⟨u(\w{4}),u(\w{4}),u(\w{4})⟩', line)
        head = members[0]
        for w, x, z in members:
            assert w not in SKIP and (w, x) not in paths
            paths[w, x] = z, head
    assert len(paths) == 659
    for w in sorted(SKIP):
        b = before_six(w)
        for move in b.legal_moves:
            x = move.uci()
            if w == 'b2b4':
                if x in SPECIAL:
                    z, head = 'b4b3', ('b2b3', x, 'c4b3')
                else:
                    z, head = fifth(x), (x, 'b2b4', 'c5b4')
            elif x == 'g2g3':
                z, head = 'h4e7', (x, w, 'f8e7')
            else:
                assert x in {'e1d1', 'e1e2'}
                z, head = 'b8c6', (x, w, 'e7h4')
            assert paths[head[:2]] == (head[2], head)
            paths[w, x] = z, head
    assert len(paths) == 692
    return paths


def replay(w, x, z):
    b = start()
    san = b.variation_san([chess.Move.from_uci(u) for u in (w, fifth(w), x, z)])
    for u in (w, fifth(w), x, z):
        assert not b.is_game_over()
        b.push_uci(u)
    assert not b.is_game_over() and b.turn == chess.WHITE and b.ep_square is None
    return b, san


def normalized(b):
    return ' '.join(b.fen().split()[:4]) + ' 0 1'


def verify():
    paths = read_table()
    expected = {(w.uci(), x.uci()) for w in start().legal_moves
                for x in before_six(w.uci()).legal_moves}
    assert set(paths) == expected
    frequencies = Counter(h for _, h in paths.values())
    assert len(frequencies) == 402 and len({w for w, _, _ in frequencies}) == 24
    assert Counter(frequencies.values()) == {1: 132, 2: 264, 4: 5, 12: 1}
    rows, data, seven = {}, set(), set()
    for head in sorted(frequencies):
        b, san = replay(*head)
        rows[head] = b, san
    assert len({board_key(b) for b, _ in rows.values()}) == 402
    clocks, flags = 0, 0
    for (w, x), (z, head) in paths.items():
        a = rows[head][0]
        b, _ = replay(w, x, z)
        assert board_key(a) == board_key(b) and a.halfmove_clock <= b.halfmove_clock
        assert not (a.castling_rights & chess.BB_RANK_8 & ~b.castling_rights)
        assert not (b.castling_rights & chess.BB_RANK_1 & ~a.castling_rights)
        clocks += (a.halfmove_clock != b.halfmove_clock)
        flags += (a.castling_rights != b.castling_rights)
        data.add(normalized(b))
        if w in SKIP:
            seven.add(normalized(b))
    assert seven <= data and len(data) == 403 and len(seven) == 33
    print('692 paths, 402 representatives. Different clocks:', clocks, 'different rights:', flags)
    buff = io.StringIO()
    out = csv.writer(buff, lineterminator='\n')
    out.writerow(['Nr', 'Zugfolge_SAN', 'Abgedeckte_Zugpaare', 'FEN', 'Spielwert'])
    for i, (head, (b, san)) in enumerate(rows.items(), 1):
        out.writerow([i, san, frequencies[head], b.fen(), 'offen'])
    return buff.getvalue(), {6: sorted(data), 7: sorted(seven)}


def run(binary, limit, positions):
    p = subprocess.run([str(binary), 'W', str(limit)], text=True, capture_output=True,
                       input=''.join(f+'\n' for f in positions), check=True)
    records = p.stderr if binary.name == 'Probe' else p.stdout
    assert [tuple(map(int, a.split())) for a in records.splitlines()] == list(enumerate([0]*len(positions)))
    return len(positions)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions must be enabled')
    parser = argparse.ArgumentParser()
    parser.add_argument('--engines', type=Path)
    parser.add_argument('--jobs', type=int, default=4)
    args = parser.parse_args()
    separate()
    table, jobs = verify()
    assert table == (HERE/'Positions.csv').read_text()
    for cap, expect in [
        ('Bxe7', (671, 466348, 150876, [('b4','cxb4'), ('f3','Bh4+'), ('f4','Bh4+')])),
        ('Nxe7', (590, 375870, 122752, [('b4','cxb4')])),
        ('Kxe7', (589, 366192, 120659, [('e5','Ke6')]))]:
        result = row_lower(cap)
        print(cap, result, flush=True)
        assert result == expect
    for limit, fs in jobs.items():
        digest = hashlib.sha256(''.join(f+'\n' for f in fs).encode()).hexdigest()
        assert digest in (HERE/'Search.txt').read_text()
        print(limit, len(fs), digest, flush=True)
        if args.engines:
            with ThreadPoolExecutor(args.jobs) as pool:
                for name in ('Probe', 'ProbeIndependent'):
                    tasks = [pool.submit(run, args.engines.resolve()/name, limit, fs[i:i+4])
                             for i in range(0, len(fs), 4)]
                    assert sum(t.result() for t in tasks) == len(fs)
                    print(name, 'no forced mate for White by move', 6+limit, flush=True)
