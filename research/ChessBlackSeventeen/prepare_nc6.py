"""Generate one representative per generic/observed Nxc6 abstraction."""
from audit_early import rows,obkey,cls,unit,generic_key
from pathlib import Path
from collections import Counter
import json,sys
def prepare(logs):
 fixtures=[[(i,tuple(map(int,l[1:]))) for i,l in enumerate(x for x in rows(log) if x[0]=='fixture')] for log in logs]
 groups={};mapping={}
 for j,ff in enumerate(fixtures):
  for i,z in ff:
   key=generic_key(z)
   if key not in groups:groups[key]=(len(groups),z)
   v=groups[key][0]
   g=[str(logs[j]),z[0],z[1],z[2],z[5]]
   if g not in mapping.setdefault(str(v),[]):mapping[str(v)].append(g)
 return fixtures,groups,mapping
if __name__=='__main__':
 path=Path(sys.argv[1]);logs=[path/f'Early{turn}-Nc6.log' for turn in (3,4)]
 fixtures,groups,mapping=prepare(logs)
 data=rows(path/'Nc6-generic.txt')
 assert {tuple(map(int,r)) for r in data}=={(i,*z) for i,z in groups.values()}
 done={int(l[1]) for p in path.glob('Nc6G*.log') for l in rows(p) if l[0]=='retry' and l[7]=='PASS'}
 passed={k for k,(i,_) in groups.items() if i in done}
 obs={}
 for stage,ff in zip((3,4),fixtures):
  for i,z in ff:
   if generic_key(z) in passed:continue
   key=obkey(z[6:],z[4],z[5])
   if key not in obs:obs[key]=(stage,i,z)
 print('generic',len(groups),'pass',len(done),'remaining observed',len(obs))
 for stage in (3,4):
  dest=path/f'Nc6Tail{stage}.txt'
  dest.write_text(''.join(' '.join(map(str,(i,*z)))+'\n' for st,i,z in obs.values() if st==stage))
