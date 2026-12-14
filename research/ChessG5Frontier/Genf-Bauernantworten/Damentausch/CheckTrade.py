"""Regenerate the finite branches, test the separating squares and run both searches on request."""
from TradeMap import root,check
from pathlib import Path
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import argparse,chess,hashlib,json,subprocess

here=Path(__file__).resolve().parent
def white_plan():
    b=root();rows={}
    for r in sorted(b.legal_moves,key=str):
        b.push(r)
        b.push_uci('g1f3')
        assert not b.is_game_over()
        for m in sorted(b.legal_moves,key=str):
            b.push(m)
            assert not b.is_game_over()
            b.push_uci('b1c3')
            assert not b.is_game_over()
            rows[str(r)+' '+str(m)]=b.fen()
            b.pop();b.pop()
        b.pop();b.pop()
    return rows

def obstacle(w):
    b=root()
    tests={}
    stats={}
    for r in sorted(b.legal_moves,key=str):
        b.push(r)
        b.push_uci(w)
        signatures=set()
        paths=0
        for m in list(b.legal_moves):
            b.push(m)
            assert not b.is_game_over()
            signatures.add((b.has_kingside_castling_rights(False),b.piece_at(chess.F8)))
            b.push_uci('c1g5')
            assert not b.is_game_over()
            for z in list(b.legal_moves):
                paths+=1
                b.push(z)
                signatures.add((b.has_kingside_castling_rights(False),b.piece_at(chess.F8)))
                b.pop()
            b.pop()
            b.pop()
        tests[str(r)]=signatures
        stats[str(r)]=paths
        b.pop()
        b.pop()
    assert not set.intersection(*tests.values())
    return stats

def compute():
    paths=check()
    assert Counter(map(len,paths))=={2:742,3:67}
    assert Counter(k[:2] for k in paths if len(k)==3)=={('d2d3','c1g5'):31,('d2d4','c1g5'):36}
    reduced={}
    for moves,fen in paths.items():
        b=chess.Board(fen)
        assert b.ep_square is None
        b.halfmove_clock=0
        b.fullmove_number=1
        reduced[b.fen()]=max(reduced.get(b.fen(),0),8-len(moves))
    white=white_plan()
    jobs={('W',n):sorted(f for f,v in reduced.items() if v==n) for n in (5,6)}
    jobs['B',7]=sorted(set(white.values()))
    stats={'paths_per_recapture':len(paths),'histories':3*len(paths),
           'full_fens':len(set(paths.values())),
           'after_black_6':sum(1 for p in paths if len(p)==2),
           'after_black_7':sum(1 for p in paths if len(p)==3),
           'white_plan_rows':len(white),
           'free_response_counts':{w:obstacle(w) for w in ('d2d3','d2d4')}}
    for (side,n),fs in jobs.items():
        stats[side+str(n)]={'positions':len(fs),'sha256':hashlib.sha256(''.join(f+'\n' for f in fs).encode()).hexdigest()}
    return stats,jobs

def verify(rows,n):
    parsed=[tuple(map(int,x.split())) for x in rows.splitlines()]
    assert parsed==[(i,0) for i in range(n)], 'Missing result or forced mate detected'

def run(binary,side,n,fs):
    p=subprocess.run([str(binary),side,str(n)],input=''.join(f+'\n' for f in fs),text=True,capture_output=True,check=True)
    verify(p.stderr if binary.name=='Probe' else p.stdout,len(fs))
    return len(fs)

if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--engines',type=Path)
    parser.add_argument('--jobs',type=int,default=4)
    args=parser.parse_args()
    assert 1<=args.jobs<=16
    stats,jobs=compute()
    saved=json.loads((here/'Results.json').read_text())
    assert saved['inputs']==stats
    print('Replayed all histories, confirmed common boards, clocks, castling and the obstruction.',flush=True)
    if args.engines:
        with ThreadPoolExecutor(args.jobs) as e:
            for alg in ('Probe','ProbeIndependent'):
                for (side,n),fs in jobs.items():
                    runs=[e.submit(run,args.engines.resolve()/alg,side,n,fs[i::args.jobs]) for i in range(args.jobs)]
                    expected=saved['search'][alg][side+str(n)]
                    assert sum(r.result() for r in runs)==expected['completed']==len(fs)
                    assert expected['forced']==0
                    print(alg,side,n,len(fs),'exclusions verified',flush=True)
    else:
        print('Use --engines to rerun the bounded mate searches.')
