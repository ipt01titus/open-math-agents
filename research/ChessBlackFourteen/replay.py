"""Re-run the recorded positive claims, including rows within diagnostic tables.
An additional successful row in a fresh run is allowed; a regression is not.
Run from any directory. Requires g++ and python-chess.
"""
import subprocess as sp
from pathlib import Path
import tempfile,re,os
root=Path(__file__).resolve().parent
repo=root.parent
def run():
    with tempfile.TemporaryDirectory(prefix='chess14-') as tmp:
        tmp=Path(tmp)
        bins={}
        inc=[f'-I{repo/f"ChessBlack{x}"/"search"}' for x in ('Thirteen','Twelve','Eleven','Ten','Nine','Five')]
        for name,src,mac in [
            ('event','b7_event',[]),('phase','b7_phase',[]),('leaf','b7_leaf',[]),
            ('trail','b7_trail_phase',[]),('leafMany','b7_leaf',['-DMANY_INTRUDERS']),
            ('trailMany','b7_trail_phase',['-DMANY_INTRUDERS']),
            ('early','early_extension',[])]:
            out=tmp/name
            sp.run(['g++','-std=c++17','-O3',*inc,*mac,str(root/'search'/(src+'.cpp')),'-o',str(out)],check=True)
            bins[name]=out
        sp.run(['g++','-std=c++17','-O3',*inc,str(repo/'ChessBlackTwelve/search/earlyd6.cpp'),'-o',str(tmp/'earlyd6')],check=True)
        bins['earlyd6']=tmp/'earlyd6'
        def compare(p,which,args):
            out=sp.run([str(bins[which]),*map(str,args)],stdout=sp.PIPE,stderr=sp.PIPE,text=True)
            assert out.returncode in (0,1),(p.name,out.returncode,out.stderr[-1000:])
            old=[x.split() for x in p.read_text().splitlines()]
            new=[x.split() for x in out.stdout.splitlines()]
            for a in old:
                if not a:continue
                prefix=a[0]
                if prefix in ('event','next','row','generic') and 'PASS' in a:
                    i=a.index('PASS')
                    assert any(x[:i+1]==a[:i+1] for x in new),(p.name,a)
                if prefix=='result' and a[-1]=='PASS':
                    assert any(x[0]=='result' and x[1]==a[1] and x[-1]=='PASS' for x in new),(p.name,a)
            print(p.name,'PASS re-run of recorded successes',flush=True)
        for p in sorted((root/'logs').glob('*.log')):
            if not p.stat().st_size:continue
            a=p.read_text().splitlines()[0].split()
            if a[0]=='generic':
                compare(p,'event',a[1:5]+['-1',32,33,0,40000000,0])
            elif a[0]=='state':
                wait=int(any(x.startswith('next 0 ') for x in p.read_text().splitlines()))
                compare(p,'phase',a[1:9]+[wait,6000000,-1])
            elif a[0]=='leaf':
                args=a[1:a.index('budget')]
                many=p.name.startswith(('b7Many-','qd8Rb7-','qd8Na6f6','rQc6'))
                phase=any(x.startswith('next ') for x in p.read_text().splitlines())
                which=('trail' if phase else 'leaf')+('Many' if many else '')
                compare(p,which,args)
            elif a[0]=='event':
                f,op,u,x,k=map(int,a[1:6])
                lo,hi,depth=map(int,p.stem.split('-')[-3:])
                compare(p,'event',[f,op,u,x,k,lo,hi,depth,6000000,0])
            elif a[0]=='first' and p.name.startswith('early14-'):
                compare(p,'earlyd6' if a[2]=='19' else 'early',a[1:5]+[2])
    sp.run(['python',str(root/'audit.py')],check=True)
if __name__=='__main__':run()
