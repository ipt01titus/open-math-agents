"""Reproduce the early W5 queen certificates and independent coverage audit.
Run from a research checkout that includes the earlier ChessBlack directories.
This repeats expensive searches; a cutoff is never treated as proof.
"""
from pathlib import Path
import tempfile,subprocess as sp,sys,json
from audit_queen import fromhist,inputrow,queen,solverkey
root=Path(__file__).resolve().parent
repo=root.parent
def stable(s):return [l.split(' @')[0] for l in s.splitlines() if l.strip()]
with tempfile.TemporaryDirectory(prefix='chess16-queen-') as name:
 tmp=Path(name)
 inc=[f'-I{repo/f"ChessBlack{x}"/"search"}' for x in ('Fifteen','Fourteen','Thirteen','Twelve','Eleven','Ten','Nine','Five')]
 for k in ('early_b7','early_handoff','early_q_event','early_q_phase','early_q_follow','concrete_early'):
  sp.run(['g++','-std=c++17','-O3',*inc,'-DMANY_INTRUDERS','-DALL_N',str(root/'search'/f'{k}.cpp'),'-o',str(tmp/k)],check=True)
 def run(k,args,log):
  result=sp.run([str(tmp/k),*map(str,args)],text=True,capture_output=True,timeout=3600)
  assert stable(result.stdout)==stable((root/'logs'/log).read_text()),(k,args,result.stderr[-200:])
  print(log,'same certificate rows',flush=True)
 run('early_b7',[5,4,1,8000000],'Early5-Qxb7.log')
 for mode in (0,2):run('early_handoff',[4,mode,20000000],f'Early5-Q-handoff-{mode}.log')
 for op,t,k in [(1,16,4),(2,18,1),(2,20,1)]:run('early_q_event',[op,t,k,40000000],f'Early5-Q-{op}-{t}-{k}.log')
 run('early_q_phase',[3,11,40000000],'Early5-Qxc6-Qd7.log')
 run('early_q_follow',[40000000],'Early5-Qxd7-Bxd7.log')
 fixtures=json.loads((root/'early-queen-fixtures.json').read_text())
 raw=[];seen=set();expected={}
 for l in (root/'logs/Early5-Q-concrete.log').read_text().splitlines():
  v=l.split();i=int(v[1]);d,q,h=fixtures[i];b=fromhist(h);k=solverkey(b,d,q)
  if v[6]!='PASS' or k in seen:continue
  seen.add(k);raw.append(inputrow(b,d,q,i));expected[i]=v
 assert len(raw)==4
 result=sp.run([str(tmp/'concrete_early'),'2','8000000'],input='\n'.join(raw)+'\n',text=True,capture_output=True,timeout=3600,check=True)
 tested=set()
 for l in result.stdout.splitlines():
  v=l.split();i=int(v[1]);assert v[:9]==expected[i][:9],(v,expected[i]);tested.add(i)
 assert tested==set(expected)
 print('Four observation states reproduced',flush=True)
assert queen()==4160
