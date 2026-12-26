#!/usr/bin/env python3
"""Regenerate and replay exact C++ cases, in bounded batches.
Only previously decisive results are required to repeat. UNKNOWN is
explicitly retained in the archive and never counted as a proof.
"""
from pathlib import Path
import tempfile,subprocess,sys,os,json,importlib.util
from concurrent.futures import ThreadPoolExecutor
from audit import P,L,rows,regenerate
R=P.parent
spec=importlib.util.spec_from_file_location('nd',R/'ChessBlackTwenty/experiments/nd8_samples.py')
a=importlib.util.module_from_spec(spec);spec.loader.exec_module(a)
modes={
 'trade':(0,5000000,22),'trade-broad':(0,5000000,23),'trade-varied':(0,5000000,23),
 'repairs':(0,5000000,23),'repairs-trade-broad':(0,5000000,23),'repairs-trade-varied':(0,5000000,23),
 'trade1':(1,5000000,23),'repair2':(2,30000000,23),'common1':(1,10000000,23),'common2':(2,30000000,23),
 'w3':(3,240000000,22)}
def run():
 names=sys.argv[1:] or [f for f in modes if modes[f][0]==0]
 with tempfile.TemporaryDirectory() as td:
  t=Path(td);rs=regenerate(t)
  for v in {modes[f][2] for f in names}:
   src=(P if v==23 else R/'ChessBlackTwentyTwo')/'search'/f'exact{v}.cpp'
   subprocess.run(['g++','-std=c++20','-O3','-I'+str(R/'ChessBlackFive/search'),str(src),'-o',str(t/f'exact{v}')],check=True)
  for fam in names:
   w,cap,version=modes[fam];expected=rows(fam)
   expected={i:v for i,v in expected.items() if v[0]!='UNKNOWN'}
   groupfile=L/'groups'/f'{fam}.json'
   if groupfile.exists():
    groups=list(json.loads(groupfile.read_text()).values())
   else:
    # Preserve the input partition of the generator.
    ids=sorted(rs[fam]);groups=[ids[j::3] for j in range(3)]
   def replay(group):
    ids=[i for i in group if i in expected]
    if not ids:return 0
    inp='\n'.join(a.packed(rs[fam][i]) for i in ids)+'\n'
    s=subprocess.check_output([str(t/f'exact{version}'),str(cap),str(w)],input=inp,text=True)
    got={}
    for line in s.splitlines():
     if line.startswith('case '):
      z=line.split();got[int(z[1])]=(z[6],int(z[11]))
    assert set(ids)==set(got)
    for i in ids:assert got[i][0]==expected[i][0],(fam,i,got[i],expected[i])
    return len(ids)
   with ThreadPoolExecutor(max_workers=int(os.environ.get('JOBS','3'))) as pool:
    print(fam,sum(pool.map(replay,groups)),'decisive values reproduced',flush=True)
if __name__=='__main__':run()
