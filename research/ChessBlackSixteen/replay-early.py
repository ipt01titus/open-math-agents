"""Reproduce the early W5 rook proofs (can take several minutes)."""
from pathlib import Path
import tempfile,subprocess as sp,sys,json
import importlib.util
_a=importlib.util.spec_from_file_location("sixteen_audit",Path(__file__).with_name("audit.py"))
_m=importlib.util.module_from_spec(_a);_a.loader.exec_module(_m)
board_input,early,late=_m.board_input,_m.early,_m.late
root=Path(__file__).resolve().parent
repo=root.parent
def stable(s):
 return [l.split(' @')[0] for l in s.splitlines() if l.strip()]
with tempfile.TemporaryDirectory(prefix='chess16-early-') as name:
 tmp=Path(name)
 inc=[f'-I{repo/f"ChessBlack{x}"/"search"}' for x in ('Fifteen','Fourteen','Thirteen','Twelve','Eleven','Ten','Nine','Five')]
 for k in ('early_b7','early_handoff','concrete_early'):
  sp.run(['g++','-std=c++17','-O3',*inc,'-DMANY_INTRUDERS','-DALL_N',str(root/'search'/f'{k}.cpp'),'-o',str(tmp/k)],check=True)
 def run(k,args,log,input=None):
  result=sp.run([str(tmp/k),*map(str,args)],input=input,text=True,capture_output=True,timeout=1800)
  assert stable(result.stdout)==stable((root/'logs'/log).read_text()),(k,args,result.stderr[-200:])
  print(log,'same certificate rows',flush=True)
 run('early_b7',[5,3,1,8000000],'Early5-Rxb7.log')
 for mode in range(3):
  run('early_handoff',[3,mode,20000000],f'Early5-handoff-{mode}.log')
 raw='\n'.join(board_input(h,i)[1] for i,h in enumerate(json.loads((root/'early-fixtures.json').read_text())))+'\n'
 run('concrete_early',[2,8000000],'Early5-concrete.log',raw)
 late();early()
