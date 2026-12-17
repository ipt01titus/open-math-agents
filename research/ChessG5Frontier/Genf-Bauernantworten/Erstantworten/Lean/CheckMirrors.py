"""Test the horizon of White move seven for Black mirroring up to k times.
Requires chess 1.11.2 and the Forcing executable, which uses the C++ programs
of the earlier package. The eight first single pawn moves are compulsory.
After a reflected first pair refrain from completing the same double push.
"""
from collections import defaultdict
from pathlib import Path
import subprocess,sys,chess
def flip(s):
    return ''.join(str(9-int(c)) if c.isdigit() else c for c in s)
def verify(b,lines):
    if b.is_checkmate():
        assert b.turn == chess.BLACK and lines == [[]]
        return
    assert not b.is_game_over(claim_draw=True)
    groups=defaultdict(list)
    for line in lines:groups[line[0]].append(line[1:])
    legal={m.uci() for m in b.legal_moves}
    if b.turn:assert len(groups)==1 and set(groups)<=legal
    else:assert set(groups)==legal
    for x,ys in groups.items():
        b.push_uci(x)
        verify(b,ys)
        b.pop()
def run(k):
    result=subprocess.run([str(Path(sys.argv[1]).resolve()),'W',str(k),str(7-k),'1'],
                          capture_output=True,text=True,check=True)
    rows={t[0]:list(map(int,t[1:])) for t in map(str.split,result.stderr.splitlines())}
    assert sorted(rows)==list('abcdefgh')
    counts={f:[0]*(7-k) for f in rows}
    openings=defaultdict(list)
    for line in result.stdout.splitlines():
        opening,branch=line.split('|')
        openings[tuple(opening.split())].append(branch.split())
    for opening,branches in openings.items():
        assert len(opening)==2*k
        f=opening[0][0]
        assert opening[0]==f+'2'+f+'3'
        assert k<2 or opening[2]!=f+'3'+f+'4'
        board=chess.Board()
        for i,m in enumerate(opening):
            assert not board.is_game_over(claim_draw=True)
            if i%2:assert m==flip(opening[i-1])
            board.push_uci(m)
        verify(board,branches)
        distance=(max(map(len,branches))+1)//2
        counts[f][distance-1]+=1
    for f,row in rows.items():
        assert row[1:]==counts[f]
        print(k,f,*row,flush=True)
    return rows
if __name__=='__main__':
    records=[run(k) for k in range(1,6)]
    for f in 'abcdefgh':
        limit=next(k for k,rows in enumerate(records,1) if sum(rows[f][1:]))
        assert limit==(5 if f=='f' else 4)
        print('Earliest mirror cutoff for a forced mate through move 7:', f, limit)
