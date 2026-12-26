"""Re-run the positive search certificates; diagnostics are not proofs.
This is intentionally conservative about missing/incomplete output.
A new run may produce additional PASS rows, but must reproduce every
positive row used by the independent audits.
"""
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
import argparse,subprocess as sp,tempfile,os,sys
root=Path(__file__).resolve().parent
repo=root.parent
logs=root/'logs'
prior=repo/'ChessBlackSeventeen'

def rows(p):return [l.split() for l in p.read_text().splitlines() if l.strip()]
def passes(s):
    out=set()
    for l in s.splitlines():
        r=l.split()
        if 'PASS' not in r:continue
        if r[0] in ('next','partition','direct','retry','source','event'):
            out.add(tuple(r[:r.index('PASS')+1]))
    return out

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('--jobs',type=int,default=3)
    ap.add_argument('--list',action='store_true')
    args=ap.parse_args()
    jobs=[]
    def add(name,tool,argv,stdin=None,mode=None,want=None):
        if want is None:want=passes((logs/name).read_text())
        if want:jobs.append((name,tool,list(map(str,argv)),stdin,mode,want))
    for f in [logs/'Direct-Qc8.log',logs/'Qc8-Kd8-Ba5-Qxb8.log',
              *sorted(logs.glob('Direct-c6-*-Kd8.log'))]:
        r=rows(f)[0]
        add(f.name,'late_trail',r[1:r.index('budget')])
    wg={int(r[0]):r for r in rows(logs/'WaitGrouped.txt')}
    for f in sorted(logs.glob('WaitG*.log')):
        i=int(f.name[5:7]);r=wg[i]
        add(f.name,'wait_partition',[4,30000000,*([2,1] if '-Qxb8' in f.name else [])],
            ' '.join(r)+'\n')
    add('ExtraQWait.log','wait_partition',[4,30000000],(logs/'ExtraQWait.txt').read_text())
    def replay_direct(pattern,table,mode=0,fixed=(),effort=12000000,depth=4):
        inp={int(r[0]):r for r in rows(logs/table)}
        for f in sorted(logs.glob(pattern)):
            good=[r for r in rows(f) if r[0]=='direct' and r[8]=='PASS']
            for r in good:
                i=int(r[1]);want={tuple(r[:9])}
                add(f.name+':'+str(i),'direct_partition',[depth,effort,*fixed],
                    ' '.join(inp[i])+'\n',mode,want)
    replay_direct('DGchunk??.log','DirectGrouped.txt')
    replay_direct('DQ[0-9].log','DirectRxc8Q.txt')
    replay_direct('Nd5groupK.log','DirectGrouped.txt',fixed=(4,3),effort=120000000)
    replay_direct('Nd5exact.log','DirectPartitions.txt')
    replay_direct('C6root*.log','DirectGrouped.txt',fixed=(20,11,21,11),effort=20000000)
    for k,mode in ((2,3),(4,4)):
        replay_direct(f'C6-{k}-chunk*.log',f'C6-{k}-Grouped.txt',mode,effort=8000000)
        replay_direct(f'C6-{k}-exact.log',f'C6-{k}-Partitions.txt',mode,effort=10000000)
    # Older, reusable exterior-observation certificates for Na5,
    # Ba5 and Nc5. Their known b2,b3,a4 and b4 exclusion are audited.
    for heavy,pin in ((3,2),(4,2),(3,4)):
        f=prior/'experiments'/f'Qc8-stack-{heavy}-{pin}.log'
        data=f.read_text()
        wanted={r for r in passes(data) if r[0] in ('source','event') and int(r[1]) in (48,50,59)}
        add(f.name,'stack_events',[0,0,heavy,pin,4,30000000,0,91,48,50,59],want=wanted)
    alt={int(r[0]):r for r in rows(logs/'Nc6AltInput.txt')}
    for f in sorted(logs.glob('NA[0-9][0-9]*.log')):
        for r in rows(f):
            if r[0]=='retry' and r[7]=='PASS':
                add(f.name,'retry_generic',[180000000 if 'large' in f.name else 30000000],
                    ' '.join(alt[int(r[1])])+'\n')
    for f in sorted(logs.glob('Ori[0-9][0-9].log')):
        add(f.name,'retry_generic',[240000000],f.with_suffix('.txt').read_text())
    print(len(jobs),'positive replay jobs',flush=True)
    if args.list:
        for n,k,a,s,m,w in jobs:print(n,k,a,m,len(w))
        return
    with tempfile.TemporaryDirectory(prefix='chess18-') as name:
        tmp=Path(name)
        inc=[f'-I{repo/f"ChessBlack{x}"/"search"}' for x in ('Seventeen','Sixteen','Fifteen','Fourteen','Thirteen','Twelve','Eleven','Ten','Nine','Five')]
        for k in sorted({j[1] for j in jobs}):
            f=root/'search'/f'{k}.cpp'
            if not f.exists():f=prior/'search'/f'{k}.cpp'
            sp.run(['g++','-std=c++17','-O3','-march=native',*inc,'-DMANY_INTRUDERS','-DALL_N',str(f),'-o',str(tmp/k)],check=True)
        def run(job):
            n,k,a,s,m,w=job
            env=dict(os.environ);env.pop('MODE',None)
            if m is not None:env['MODE']=str(m)
            z=sp.run([str(tmp/k),*a],input=s,text=True,capture_output=True,timeout=7200,env=env)
            missing=w-passes(z.stdout)
            assert z.returncode in (0,1) and not missing,(n,missing,z.stderr[-500:])
            print(n,len(w),'positive rows reproduced',flush=True)
        with ThreadPoolExecutor(max_workers=args.jobs) as ex:list(ex.map(run,jobs))
    for k in ('audit_wait.py','audit_direct.py','audit_nc6_alt.py'):
        sp.run([sys.executable,str(root/k)],check=True)
if __name__=='__main__':main()
