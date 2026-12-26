"""Generate exact-rule computational replays of the complete forced mates.
Use the previous independently checked concrete board encoding.
Each case is checked from the post-reply position; legal histories and
draw options are audited separately by trade_witnesses.py.
"""
from pathlib import Path
import sys,json,importlib.util
root=Path(__file__).resolve().parents[2]
spec=importlib.util.spec_from_file_location('prevlean',root/'ChessBlackTwentyTwo/experiments/generate_lean_mates.py')
m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m)
out=Path(sys.argv[1]);out.mkdir(parents=True,exist_ok=True)
data=[]
for fam in (sys.argv[3:] or ['repairs','repairs-trade-broad','repairs-trade-varied']):
 for w in json.loads((Path(sys.argv[2])/fam/'witnesses.json').read_text()):data.append((fam,w))
for g in range(10):
 s=m.hdr.replace('import MateChecker','import WhiteAttack')+'\n'
 for index,(fam,w) in enumerate(data[g::10]):
  s+=f'def pos{index} : Position :=\n  {m.pos(w)}\n'
  s+=f'def tree{index} : MateCert :=\n  {m.tree(w["tree"])}\n'
  s+=f'#eval IO.println ("case {fam} {w["id"]} " ++ toString (whiteAttackCheck 4 pos{index} 4 2 0 ({m.mv(w["first"])}) tree{index}))\n\n'
 (out/f'TradeTraces{g}.lean').write_text(s)
print('generated',len(data),'exact-rule replays')
