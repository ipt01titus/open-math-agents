"""Re-run the positive certificate rows (slow; no use of OPEN as proof).
Default: all newly closed a5/b5/early/b7 subfamilies. --diagnostics also
retries the incomplete Nxc6 rows. Each result must independently pass;
a better search is allowed to close additional rows.
"""
from pathlib import Path
import tempfile,subprocess as sp,sys,argparse
from concurrent.futures import ThreadPoolExecutor
root=Path(__file__).resolve().parent
repo=root.parent
logs=root/'logs'
def load(n):return (logs/n).read_text()
def keys(s):
 out=set()
 for l in s.splitlines():
  r=l.split()
  if not r or 'PASS' not in r:continue
  kind=r[0];j=r.index('PASS')
  if kind=='case':r=r[:8]+r[9:j+1] # NEW/REF is just caching
  elif kind in ('group','finalevent','next','retained','double','waitobserved','retry','final'):r=r[:j+1]
  else:continue
  out.add(tuple(r))
 return out

def main():
 ap=argparse.ArgumentParser()
 ap.add_argument('--diagnostics',action='store_true')
 ap.add_argument('--jobs',type=int,default=3)
 ap.add_argument('--effort',type=int,default=8000000,help='early-plan and retry budget')
 args=ap.parse_args()
 jobs=[]
 def add(name,tool,argv,stdin=None):
  jobs.append((name,tool,list(map(str,argv)),stdin))
 for name,target,kind,ref,rest in [
   ('Early4-Qe7.log',12,4,0,[3,12,6,21,12,11]),
   ('Early4-Bd6.log',19,2,1,[10,19,6,21,3,11])]:
  add(name,'early_plan',[4,target,kind,ref,args.effort,1,*rest])
 for p in ('aa','ab'):
  add('Bd6Rep'+p+'.log','early_residual',[2,3000000,0],load('Bd6Rep'+p))
 add('QuietSwap25.log','quiet_swap',[25,8000000,1])
 add('QuietA24.log','quiet_transfer17',[24,8000000,0,1])
 for k in range(4):add(f'QuietA24Type{k}.log','quiet_a5_retained',[k,12000000,0])
 for name,rest,eff in [
   ('Qc8-wait-Kd8.log',['11,2','4,3'],8000000),
   ('Qc8-Kd8-Rxc8-Kxc8.log',['11,2','4,3','1,0,2,3','3,2'],10000000),
   ('Qc8-Kd8-Rxc8-Bxc8.log',['11,2','4,3','1,0,2,3','20,2'],10000000)]:
  add(name,'late_trail',[1,0,eff,1,*rest])
 for n in (33,35):
  for q in (38,47):
   extra=3 if n==33 else 1
   add(f'KingKnown-{n}-{q}-{extra}.log','king_double_known',[n,q,2,3000000,extra])
 for p in sorted(logs.glob('KingWait-*.log')):
  r=p.read_text().split()
  if 'PASS' in r:
   add(p.name,'king_wait_observed',[r[1],r[2],2,3000000,*r[3:r.index('budget')]])
 if args.diagnostics:
  for turn,rest in [(3,[9,18,2,20,6,21,3,11]),(4,[9,18,6,21,3,11])]:
   add(f'Early{turn}-Nc6.log','early_plan',[turn,18,1,1,args.effort,1,*rest])
  for p in ('aa','ab','ac','ad'):
   add('Nc6G'+p+'.log','retry_generic',[args.effort],load('Nc6G'+p))
  for p in sorted(logs.glob('Nc6Obs*.log')):
   ids={int(l.split()[1]) for l in p.read_text().splitlines() if 'PASS' in l.split()}
   data='\n'.join(l for l in p.with_suffix('.txt').read_text().splitlines() if int(l.split()[0]) in ids)+'\n'
   if ids:
    if 'Fixed' in p.stem or 'ExtraQd7' in p.stem:
     positive=[l.split() for l in p.read_text().splitlines() if 'PASS' in l.split()]
     assert len(positive)==1
     f,t=positive[0][10:12]
     add(p.name,'fixed_residual17',[2,1500000 if 'ExtraQd7' in p.stem else 500000,f,t],data)
    else:add(p.name,'residual17',[2,3000000,0],data)
 with tempfile.TemporaryDirectory(prefix='chess17-') as name:
  tmp=Path(name)
  inc=[f'-I{repo/f"ChessBlack{x}"/"search"}' for x in ('Sixteen','Fifteen','Fourteen','Thirteen','Twelve','Eleven','Ten','Nine','Five')]
  for k in sorted({j[1] for j in jobs}):
   sp.run(['g++','-std=c++17','-O3','-march=native',*inc,'-DMANY_INTRUDERS','-DALL_N',str(root/'search'/f'{k}.cpp'),'-o',str(tmp/k)],check=True)
  def run(job):
   n,k,a,s=job
   want=keys(load(n))
   assert want,n
   z=sp.run([str(tmp/k),*a],input=s,text=True,capture_output=True,timeout=3600)
   missing=want-keys(z.stdout)
   assert z.returncode in (0,1) and not missing,(n,missing,z.stderr[-500:])
   print(n,len(want),'expected positive rows reproduced',flush=True)
  with ThreadPoolExecutor(max_workers=args.jobs) as ex:list(ex.map(run,jobs))
 # Exact event coverage and the original witness moves are independently audited.
 for script,argv in [('audit_quiet.py',[]),('audit_late.py',[]),
                     ('audit_early.py',[logs/'Early4-Qe7.log']),
                     ('audit_early.py',[logs/'Early4-Bd6.log',logs/'Early4-Bd6-concrete.log'])]+(
                     [('audit_nc6.py',[])] if args.diagnostics else []):
  sp.run([sys.executable,str(root/script),*map(str,argv)],check=True)
if __name__=='__main__':main()
