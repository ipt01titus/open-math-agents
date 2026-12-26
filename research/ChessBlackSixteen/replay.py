"""Reproduce the finite successful certificate rows and the isolated gaps.

The larger search remains an external computation, not a Lean theorem.
Run from the common research directory, with all earlier ChessBlack*
directories available. Use --both to also try the previous n-limit.
"""
from pathlib import Path
import tempfile, subprocess as sp, concurrent.futures as cf, argparse
root=Path(__file__).resolve().parent
repo=root.parent
def specs():
 jobs=[]
 def obs(name,args,answer):
  jobs.append((name,'observe',args,('row','0','32',str(args[7]),'PASS',str(answer[0]),str(answer[1]))))
 # The R-first Qxc6 residue. Only the known pawn b2, the retreating
 # rook and the original light bishop are observed.
 b=[3,2,18,4,0,32,33]
 for k in (38,47):
  for q in (33,41):
   obs(f'Qxc6-retreat-B{k}-R{q}',b+[2 if k==38 else 3,8000000,-1,0,
       '1,9','2,-1,9,3','4,3',f'3,{q},1',f'4,{k},2','4,49,0'],
       (21,38) if k==38 else (11,2))
  obs(f'Qxc6-Nc5-B{k}',b+[2,8000000,-1,0,
      '1,9','2,-1,9,3','4,3','2,-1,26,1',f'4,{k},2','4,49,0'],(11,2))
 # Six previously open third events after Rxb7 Rb8 Rxb8+ Nxb8.
 # Negative observations exclude UNOBSERVED B/Q on a4.
 b=[3,1,1,3,0,32,33,2,8000000,-1,0,'18,1']
 for t,k,f,to in [(1,3,11,2),(1,4,11,2),(11,2,20,11),(11,4,20,11),
                  (19,1,11,19),(21,1,12,21)]:
  for p in ([49] if t==1 else [49,41]):
   obs(f'Direct-E{t}-{k}-P{p}', b+[f'2,-1,{t},{k}',f'4,{p},0','6,32,2','6,32,4'],(f,to))
 # Entire finite frontiers. Exact open-event keys asserted independently.
 def phase(name,tool,args,total,gaps):
  jobs.append((name,tool,args,('phase',str(total),str(gaps),'cuts','0')))
 phase('Qxc6-king-d8','trail',[3,2,18,4,-1,32,33,0,40000000,-1,1,'1,9','2,-1,9,3','4,3'],59,2)
 phase('Direct-Nxb8','phase',[3,1,1,3,18,1,-1,-1,1,40000000,-1],94,6)
 phase('Direct-Nxd6-exd6','trail',[3,1,1,3,-1,32,33,0,40000000,-1,1,'18,1','2,-1,19,1','12,19'],94,2)
 phase('Direct-Nxf6-gxf6','trail',[3,1,1,3,-1,32,33,0,40000000,-1,1,'18,1','2,-1,21,1','14,21'],96,2)
 for p in (0,1):
  phase(f'First-Kd8-Rb8-Rxb8-P{p}','kingearly',[p,2,12000000],86,0)
 return jobs
def main():
 ap=argparse.ArgumentParser()
 ap.add_argument('--both',action='store_true')
 ap.add_argument('--write',action='store_true',help='write regenerated logs, not the default')
 ap.add_argument('--jobs',type=int,default=3)
 a=ap.parse_args()
 with tempfile.TemporaryDirectory(prefix='chess16-') as name:
  tmp=Path(name)
  inc=[f'-I{repo/f"ChessBlack{x}"/"search"}' for x in ('Fifteen','Fourteen','Thirteen','Twelve','Eleven','Ten','Nine','Five')]
  src={'observe':root/'search'/'observe.cpp','kingearly':root/'search'/'kingearly.cpp',
       'phase':repo/'ChessBlackFourteen/search/b7_phase.cpp','trail':repo/'ChessBlackFourteen/search/b7_trail_phase.cpp'}
  for suffix in (['All','Many'] if a.both else ['All']):
   macro=['-DMANY_INTRUDERS']+(['-DALL_N'] if suffix=='All' else [])
   for k,v in src.items():
    sp.run(['g++','-std=c++17','-O3',*inc,*macro,str(v),'-o',str(tmp/k)],check=True)
   def run(job):
    name,tool,args,want=job
    out=sp.run([str(tmp/tool),*map(str,args)],capture_output=True,text=True,timeout=900)
    lines=out.stdout.splitlines()
    okay=any(tuple(l.split()[:len(want)])==want for l in lines)
    if tool=='observe':okay=okay and out.returncode==0 and lines[-1].split()[:3]==['cover','1','0'] and 'stats' in out.stderr and all(l.split()[3]=='0' for l in out.stderr.splitlines() if l.startswith('stats '))
    if not okay: print(name,suffix,'OPEN OR DIFFERENT',out.stdout[-200:],out.stderr[-200:],flush=True);return False
    if a.write:
     (root/'logs'/f'{name}-{suffix}.log').write_text(out.stdout+out.stderr)
    print(name,suffix,'PASS expected',flush=True)
    return True
   with cf.ThreadPoolExecutor(max_workers=a.jobs) as ex:
    flags=list(ex.map(run,specs()))
   if not all(flags):raise SystemExit('Not all expected certificates reproduced for '+suffix)
if __name__=='__main__':main()
