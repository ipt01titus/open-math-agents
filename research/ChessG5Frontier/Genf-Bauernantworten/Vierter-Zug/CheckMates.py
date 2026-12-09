"""Recompute both bounded mate results at all seven roots, using independent move generators."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import json
import subprocess
import sys

here = Path(__file__).resolve().parent
engines = Path(sys.argv[1]).resolve()
def verify(item):
    fen,side,depth=item
    for name in ('Probe', 'ProbeIndependent'):
        result=subprocess.run([str(engines/name),side,str(depth)],input=fen+'\n',
                              capture_output=True,text=True,check=True)
        pair=result.stderr if name=='Probe' else result.stdout
        assert pair.split()==['0','0'], (name,fen,pair)
if __name__=='__main__':
    data=json.loads((here/'material.json').read_text())
    with ThreadPoolExecutor(4) as pool:
        list(pool.map(verify,[(r['fen'],side,depth) for r in data for side,depth in [('W',6),('B',5)]]))
    print('Seven roots confirmed with both legal move generators.')
