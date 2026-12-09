"""Validate the chess histories, exact mate witnesses and complete coverage of the six-move census."""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import subprocess
import chess

p=Path(__file__).resolve().parent
def rows(name):
    return [json.loads(s) for s in (p/name).read_text().splitlines()]
def verify_win(board, paths):
    if board.is_checkmate():
        assert board.turn==chess.BLACK and paths==[[]]
        return
    assert all(paths)
    choices={line[0] for line in paths}
    if board.turn==chess.BLACK:
        assert choices=={m.uci() for m in board.legal_moves}
    else:
        assert len(choices)==1
    for u in choices:
        q=board.copy();q.push_uci(u)
        verify_win(q,[l[1:] for l in paths if l[0]==u])
def replay(sans):
    b=chess.Board()
    for m in sans:b.push_san(m)
    return b
def check_replies():
    data=rows('replies.jsonl')
    for tag in {r['tag'] for r in data}:
        subset=[r for r in data if r['tag']==tag]
        b=replay(subset[0]['wline'])
        assert len(subset)==b.legal_moves.count()
        assert {r['reply'] for r in subset}=={m.uci() for m in b.legal_moves}
        for r in subset:
            q=b.copy();m=q.parse_san(r['san']);assert m.uci()==r['reply'];q.push(m)
            assert q.fen()==r['fen']
            if r['mate']:
                verify_win(q,r['tree'])
                assert r['mate']==(max(map(len,r['tree']))+1)//2
                if r['tag']=='g-bishop' and r['mate']==1:
                    q.push_san('Qxf7#');assert q.is_checkmate()
    for tag,counts in [('g-bishop',{0:4,1:20,3:1}),('c-queen',{0:3})]:
        assert dict(Counter(r['mate'] for r in data if r['tag']==tag))==counts
    return data
def census():
    base=replay(['e4','e5'])
    direct={}
    for row in rows('horizon6.jsonl')+rows('horizon6-retry.jsonl'):
        direct[(row['white'],row['black'])]=row
    split=rows('split-six.jsonl')
    expected={(u.uci(),v) for u in base.legal_moves for v in ('c7c5','g7g5')}
    assert set(direct)==expected and len(expected)==58
    missing=set()
    jobs=[]
    result=[]
    for key,r in sorted(direct.items()):
        b=base.copy();b.push_uci(key[0]);b.push_uci(key[1]);assert b.fen()==r['fen']
        if r.get('Probe')==0 and r.get('ProbeIndependent')==0:
            jobs.append((6,b.fen(),0))
            result.append(dict(white=key[0],black=key[1],method='direct'))
            continue
        missing.add(key)
        witnesses=[z for z in split if (z['white'],z['black'])==key]
        assert len(witnesses)==b.legal_moves.count()
        assert {w['first'] for w in witnesses}=={m.uci() for m in b.legal_moves}
        for w in witnesses:
            q=b.copy();q.push_uci(w['first']);q.push_uci(w['reply']);assert q.fen()==w['fen']
            jobs.append((5,q.fen(),0))
        result.append(dict(white=key[0],black=key[1],method='all white moves',witnesses=len(witnesses)))
    assert {(r['white'],r['black']) for r in split}==missing
    assert len(split)==142 and len(missing)==4
    return result,jobs
def run_probe(task,folder):
    depth,fen,expected=task
    for name in ('ProbeIndependent','Probe'):
        run=subprocess.run([str(folder/name),'W',str(depth)],input=fen+'\n',capture_output=True,text=True,check=True)
        result=run.stderr if name=='Probe' else run.stdout
        assert result.strip().split()==['0',str(expected)],(name,task,result)

if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--engines',type=Path,help='Replay all bounded mate searches using both compiled probes')
    parser.add_argument('--jobs',type=int,default=4)
    args=parser.parse_args()
    replies=check_replies()
    summary,jobs=census()
    if args.engines:
        jobs += [(r['checked'],r['fen'],r['mate']) for r in replies]
        with ThreadPoolExecutor(args.jobs) as pool:
            list(pool.map(lambda t:run_probe(t,args.engines.resolve()),jobs))
        print('Both move generators confirmed all',len(jobs),'search tasks.')
    print(len(summary),'roots with no forced White mate within six White moves. 54 direct checks, four split roots with 142 legal replies.')
    print('Verified 21 complete forced mate trees and all seven surviving replies of the two critical nodes.')
