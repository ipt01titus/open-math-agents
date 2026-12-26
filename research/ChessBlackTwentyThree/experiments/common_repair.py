"""Generate the shared B(e6)-c8 response at every refuted trade."""
from pathlib import Path
import json,sys,importlib.util
root=Path(__file__).resolve().parents[2]
spec=importlib.util.spec_from_file_location('nd',root/'ChessBlackTwenty/experiments/nd8_samples.py');m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m)
p=Path(sys.argv[1]);out=p/'common2';out.mkdir(exist_ok=True)
rs=[]
for f in ['repairs','repairs-trade-broad','repairs-trade-varied']:
 rows=[r for r in json.loads((p/f/'records.json').read_text()) if r['reply']=='e6c8']
 for r in rows:r.update(family=f,old_id=r['id'],id=len(rs));rs.append(r)
assert len(rs)==98
(out/'records.json').write_text(json.dumps(rs,separators=(',',':'))+'\n')
for j in range(3):(out/f'in{j}').write_text('\n'.join(m.packed(r) for r in rs[j::3])+'\n')
