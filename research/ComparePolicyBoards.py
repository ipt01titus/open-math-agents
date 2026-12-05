"""Count distinct boards in the previously published expanded Scandinavian White policy."""
from collections import Counter
import json
from pathlib import Path
import sys
import chess


def board(line):
    position = chess.Board()
    for uci in line:
        position.push_uci(uci)
    return position


def legal(line):
    return [m.uci() for m in board(line).legal_moves]


def main():
    data = json.loads(Path(sys.argv[1]).read_text())
    shared = {row['id'] for row in data['reply_counts']}
    e4 = ['e2e4']
    captured = ['e2e4','d7d5','e4d5']
    rows = [('first',e4+[m]) for m in legal(e4) if m not in shared and m != 'd7d5']
    rows += [('second',captured+[m]) for m in legal(captured) if m not in shared and m != 'd8d5']
    rows += [('common',e4+[m,'b1c3','d7d5','e4d5']) for m in shared]
    rows += [('sibling',e4+[a,'b1c3',b]) for a,b in data['compression']['representatives']]
    rows += [('tail',r['lines'][-1]) for r in data['opening_families']]
    print(json.dumps(dict(families=Counter(name for name,_ in rows),obligations=len(rows),
                          distinct_boards=len({board(line)._transposition_key() for _,line in rows})),indent=2))


if __name__ == '__main__':
    main()
