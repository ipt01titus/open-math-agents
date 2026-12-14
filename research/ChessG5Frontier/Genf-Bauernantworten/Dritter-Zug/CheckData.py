"""Rebuild both move maps and optionally rerun the two exact bounded mate searches."""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import csv
import hashlib
import io
import json
from pathlib import Path
import subprocess

import chess

here = Path(__file__).resolve().parent
D = ('b8d7','c8d7','d8d7','e8d7')
K, Q = 'e8f7', 'd8e7'
choices = {frozenset((K,Q,d)) for d in D}

def flip(s):
    return s.translate(str.maketrans('12345678','87654321'))

def start():
    b = chess.Board()
    b.push_san('e4')
    b.push_san('e5')
    return b

def minimum(rows):
    # Every cover has to meet the shortest remaining row. Search every such branch.
    unique = sorted(set(map(frozenset, rows)), key=lambda x: (len(x),sorted(x)))
    core = []
    for r in unique:
        if not any(t <= r for t in core):
            core.append(r)
    def search(left, picked):
        if not left:
            yield picked
        elif len(picked) < 3:
            for z in sorted(left[0]):
                yield from search([r for r in left if z not in r],picked | {z})
    return set(search(core, frozenset()))

def scan(pawn, writer):
    b = start()
    fields = {}
    immediate = []
    edges = 0
    replies = Counter()
    seconds = sorted(b.legal_moves,key=str)
    assert len(seconds) == 29
    for u in seconds:
        san = b.san(u)
        b.push(u)
        b.push_uci(pawn)
        counts = Counter()
        for w in sorted(b.legal_moves,key=str):
            b.push(w)
            assert not b.is_game_over()
            kind = str(w)[2:4]
            menu = {K} if kind == 'f7' else set(D) if kind == 'd7' else {Q}
            counts[kind if kind in ('f7','d7') else 'e7'] += 1
            row = {str(m) for m in b.legal_moves}
            assert row & {K,Q,*D} == menu
            edges += len(row)
            kept = set()
            for z in row:
                b.push_uci(z)
                if z in menu:
                    fields[(str(u),str(w),z)] = b.fen()
                # Only checking moves can deliver mate.
                lost = False
                for m in b.legal_moves:
                    if not b.gives_check(m):
                        continue
                    b.push(m)
                    lost = b.is_checkmate()
                    b.pop()
                    if lost:
                        break
                if not lost:
                    kept.add(z)
                b.pop()
            immediate.append(kept)
            assert menu <= kept
            b.pop()
        writer.writerow([san,pawn[:1]+'5',sum(counts.values()),counts['e7'],counts['f7'],counts['d7']])
        replies.update(counts)
        b.pop()
        b.pop()
    assert minimum(immediate) == choices
    return fields, dict(paths=len(immediate),legal=edges,allow_mate_in_one=edges-sum(map(len,immediate)),
                        routes=dict(replies),endpoints=len(fields),fens=len(set(fields.values())))

def mirror(pawn, fields):
    # Replay from the actual start, including every legal Black second and third move.
    f = pawn[0]
    b = start()
    b.push_uci(f+'2'+f+'3')
    used = set()
    for v in list(b.legal_moves):
        b.push(v)
        b.push_uci(f+'3'+f+'4')
        for t in list(b.legal_moves):
            b.push(t)
            assert not b.is_game_over()
            options = {flip(str(z)) for z in b.legal_moves} & {K,Q,*D}
            assert options
            for z in options:
                key = (flip(str(v)),flip(str(t)),z)
                b.push_uci(flip(z))
                assert b.mirror().fen().split()[:5] == fields[key].split()[:5]
                used.add(key)
                b.pop()
            b.pop()
        b.pop()
        b.pop()
    assert used == set(fields)

def probe(folder, name, fens, depth):
    r = subprocess.run([str(folder/name),'W',str(depth)],input=''.join(s+'\n' for s in fens),
                       text=True,capture_output=True,check=True)
    rows = r.stderr if name == 'Probe' else r.stdout
    got = [tuple(map(int,l.split())) for l in rows.splitlines()]
    assert got == [(i,0) for i in range(len(fens))], name
    return len(got)

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--engines',type=Path,help='Directory containing Probe and ProbeIndependent')
    parser.add_argument('--jobs',type=int,default=4)
    parser.add_argument('--write',action='store_true',help='Regenerate counts and full result after probing')
    a = parser.parse_args()
    assert not a.write or a.engines
    assert 1 <= a.jobs <= 32
    table = io.StringIO()
    writer = csv.writer(table,delimiter=';',lineterminator='\n')
    writer.writerow(['Weiss 2 (SAN)','Schwarz 2','Weisse dritte Zuege','De7','Kxf7','Schlag auf d7'])
    fens = set()
    stats = {}
    for p in ['c7c5','g7g5']:
        fields,stats[p] = scan(p,writer)
        mirror(p,fields)
        fens.update(fields.values())
    fens = sorted(fens)
    assert len(fens) == 1374
    stats['positions'] = len(fens)
    stats['sha256_fen'] = hashlib.sha256(''.join(s+'\n' for s in fens).encode()).hexdigest()
    assert stats['c7c5']['paths'] == 874 and stats['g7g5']['paths'] == 868
    print(json.dumps(stats,sort_keys=True),flush=True)
    print('Both mirrored maps and the four minimum repertoires verified.',flush=True)
    if a.engines:
        with ThreadPoolExecutor(a.jobs) as pool:
            for solver in ('Probe','ProbeIndependent'):
                jobs = [pool.submit(probe,a.engines.resolve(),solver,fens[i::a.jobs],6) for i in range(a.jobs)]
                stats[solver] = {'checked':sum(j.result() for j in jobs),'forced_mate_in_6_or_less':0}
                print(solver,stats[solver],flush=True)
    counts = here/'Antworten.csv'
    data = here/'Ergebnis.json'
    if a.write:
        counts.write_text(table.getvalue())
        data.write_text(json.dumps(stats,indent=2,sort_keys=True)+'\n')
    else:
        assert counts.read_text() == table.getvalue()
        saved = json.loads(data.read_text())
        for key in stats:
            assert stats[key] == saved[key]
        if not a.engines:
            print('The deeper searches were not rerun. Use --engines to check the six-move bound.')

if __name__ == '__main__':
    main()
