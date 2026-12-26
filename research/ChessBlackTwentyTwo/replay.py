#!/usr/bin/env python3
"""Replay decisive exact searches using archived, legal position histories.
No synthesis or theorem assumption. Rebuilds the same C++ search twice."""
from pathlib import Path
import tempfile,subprocess,sys,os,json
from concurrent.futures import ThreadPoolExecutor
import importlib.util
import chess
from audit import P,L,records
R=P.parent
spec=importlib.util.spec_from_file_location('seed',R/'ChessBlackTwenty/experiments/nd8_samples.py')
a=importlib.util.module_from_spec(spec);spec.loader.exec_module(a)
fixed,broad,varied=[records(d) for d in ['fixed','broad','varied']]
old={r['id']:r for f in (R/'ChessBlackTwentyOne/logs/targets').glob('samples-*.json') for r in json.loads(f.read_text())}
roots={}
for i in {r['source'] for r in fixed.values()}:
    b=chess.Board()
    for u in old[i]['history'][:-2]:b.push_uci(u)
    roots[i]=dict(id=i,d=4,q=2,fen=b.fen())
modes={
    'full2':(roots,30000000,2,1,True),
    'qd8w2':(fixed,30000000,2,1,False),
    'fixed':(fixed,4000000,1,1,False),
    'broad':(broad,1500000,0,0,False),
    'varied':(varied,1500000,0,0,False),
    'broad1':(broad,4000000,1,1,False),
    'varied1':(varied,4000000,1,1,False),
    'w2':(roots,4000000,2,0,False),
    'warm2':(roots,16000000,2,1,False),
    'warm2more':(roots,25000000,2,1,False),
}
def groups(mode):
    rows,cap,w,warm,full=modes[mode]
    batch=[]
    for line in (L/(mode+'.log')).read_text().splitlines():
        if line.startswith('# '):
            if batch:yield batch;batch=[]
        elif line.startswith('case '):
            r=line.split();batch.append((int(r[1]),r[6]))
    if batch:yield batch
def main():
    chosen=sys.argv[1:] or ['full2','qd8w2','fixed','broad1','varied1']
    jobs=int(os.getenv('JOBS','4'))
    with tempfile.TemporaryDirectory() as t:
        t=Path(t);flags=['-std=c++20','-O3','-I'+str(R/'ChessBlackFive/search')]
        for full in [False,True]:
            subprocess.run(['g++',*flags,*(['-DFULL_CHECK_ENUM'] if full else []),str(P/'search/exact22.cpp'),'-o',str(t/('full' if full else 'exact'))],check=True)
        def run(task):
            mode,batch=task;rows,cap,w,warm,full=modes[mode]
            inp='\n'.join(a.packed(rows[i]) for i,v in batch)+'\n'
            out=subprocess.run([str(t/('full' if full else 'exact')),str(cap),str(w),str(warm)],input=inp,text=True,stdout=subprocess.PIPE,check=True)
            data=[x.split() for x in out.stdout.splitlines() if x.startswith('case ')]
            assert len(data)==len(batch)
            for x,(i,v) in zip(data,batch):
                assert int(x[1])==i
                # Capped old attempts need not reproduce UNKNOWN exactly.
                if v!='UNKNOWN':assert v==x[6] and int(x[11])==0,(mode,i,v,x)
            print(mode,len(batch),'replayed',flush=True)
        with ThreadPoolExecutor(max_workers=jobs) as ex:
            list(ex.map(run,[(m,b) for m in chosen for b in groups(m)]))
        print('All decisive exact results reproduced.')
if __name__=='__main__':main()
