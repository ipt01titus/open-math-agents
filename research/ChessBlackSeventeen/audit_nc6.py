"""Audit additional reordered and observed proofs under the same prefixes.
Incomplete runs are counted conservatively: an absent row is not PASS.
"""
from pathlib import Path
from audit_early import verify,rows,obkey,generic_key
from prepare_nc6 import prepare
import sys
def supplement(path):
 files=[path/f'Early{turn}-Nc6.log' for turn in (3,4)]
 fixtures,groups,mapping=prepare(files)
 inputs={int(l[0]):tuple(map(int,l[1:])) for l in rows(path/'Nc6-generic.txt')}
 assert inputs=={i:z for i,z in groups.values()}
 generic={}
 for log in sorted(path.glob('Nc6G*.log')):
  for l in rows(log):
   assert l[0]=='retry'
   i,j,t,k,d,q=map(int,l[1:7]);z=inputs[i]
   assert (j,t,k,d,q)==(*z[:3],*z[4:6])
   assert l[7] in ('PASS','OPEN')
   if l[7]=='PASS':generic[generic_key(z)]=True
 obs={}
 for log in sorted(path.glob('Nc6Obs*.log')):
  for l in rows(log):
   assert l[0]=='case'
   i,j,t,k,r,d,q=map(int,l[1:8]);z=fixtures[0][i][1]
   assert z[:6]==(j,t,k,r,d,q)
   assert l[9] in ('PASS','OPEN')
   if l[9]=='PASS':obs[obkey(z[6:],d,q)]=tuple(map(int,l[10:12]))
 print('supplement',len(generic),'generic positive,',len(obs),'observed positive')
 return (set(generic),obs)
if __name__=='__main__':
 path=Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).with_name('logs')
 sup=supplement(path)
 done=0
 for turn in (3,4):
  n,_=verify(path/f'Early{turn}-Nc6.log',supplement=sup);done+=n
 print('total Nxc6 closed',done,'/ 53')
