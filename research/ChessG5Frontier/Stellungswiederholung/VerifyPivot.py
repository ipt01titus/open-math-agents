"""Check the seven-move lower bound from the opening using either published exact mate solver."""
import argparse
import concurrent.futures
import json
from pathlib import Path
import subprocess

import chess

parser = argparse.ArgumentParser()
parser.add_argument('solver',type=Path,help='Probe or ProbeIndependent from the ordering source package')
parser.add_argument('cover',type=Path,help='JSON lines with White moves and one Black response per move')
parser.add_argument('--workers',type=int,default=2)
args = parser.parse_args()
solver = args.solver.resolve()
root = chess.Board()
for move in ('g1f3','g8f6','f3e5','f6e4'):
    root.push_uci(move)
def check(fen,attacker,limit):
    result = subprocess.run([str(solver),attacker,str(limit)],input=fen+'\n',capture_output=True,text=True,check=True)
    where = result.stderr if solver.name=='Probe' else result.stdout
    assert where.strip() == '0 0', (fen,attacker,limit,where)
    if solver.name=='Probe':
        assert not result.stdout.strip()
def verify(row):
    board = root.copy()
    for uci in (row['white'],row['black']):
        assert not board.is_game_over()
        board.push_uci(uci)
    assert board.fen() == row['fen']
    check(row['fen'],'W',6)
    return row['white']+' '+row['black']
rows = [json.loads(line) for line in args.cover.read_text().splitlines()]
assert len(rows) == len({r['white'] for r in rows}) == 26
assert {r['white'] for r in rows} == {m.uci() for m in root.legal_moves}
check(root.fen(),'B',7)
print('Black has no forced mate within seven Black moves.',flush=True)
with concurrent.futures.ThreadPoolExecutor(max_workers=args.workers) as pool:
    for pair in pool.map(verify,rows):
        print(pair,flush=True)
print('All 26 legal White moves have a verified Black response that survives six more White moves.')
print('No forced mate within seven moves for either side. Verifier:',solver.name)
