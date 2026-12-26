"""Generate independent exact-rule replay for the sixteen Qc8 refutations."""
from pathlib import Path
import json,sys
from generate_lean_mates import pos,mv,tree,hdr
ws=json.loads(Path(sys.argv[1]).read_text())
assert len(ws)==16
out=Path(sys.argv[2]);out.mkdir(exist_ok=True,parents=True)
for g in range(2):
    text=hdr.replace('import MateChecker','import WhiteAttack')
    for w in ws[g::2]:
        i=w['id']
        text+=f'\ndef pos{i} : Position :=\n  {pos(w)}\ndef tree{i} : MateCert :=\n  {tree(w["tree"])}\n'
        text+=f'#eval IO.println ("Qc8 case {i} " ++ toString (whiteAttackCheck 4 pos{i} 4 2 0 ({mv(w["first"])}) tree{i}))\n'
    (out/f'Qc8Samples{g}.lean').write_text(text)
