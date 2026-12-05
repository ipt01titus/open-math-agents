"""Reproduce the finite bounds from their source catalogues and rational dual."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from tempfile import TemporaryDirectory
import os
import subprocess
import sys

ROOT=Path(__file__).resolve().parent
BANDS=ROOT.parent/'sudoku-bands'
MIXED=ROOT.parent/'sudoku-mixed-trades'


def verify(work):
    def run(args):
        subprocess.run(args,cwd=work,check=True)
    programs={**{p:BANDS for p in ('band_types','triples')},
              **{p:MIXED for p in ('local_counts','eight','transfer','forcing','box_transfer')},
              **{p:ROOT for p in ('power','edge_boxes','exits','contraction','direct')}}
    def compile_one(item):
        p,directory=item
        run([os.environ.get('CXX','g++'),'-O3','-march=native','-std=c++20',directory/(p+'.cpp'),'-o',p])
    with ThreadPoolExecutor(max_workers=2) as pool:
        list(pool.map(compile_one,programs.items()))
    with (work/'bands.txt').open('w') as stream:
        subprocess.run(['./band_types'],cwd=work,stdout=stream,check=True)
    run(['./triples','fills.txt','triples.txt'])
    def mixed():
        run(['./local_counts','bands.txt','27','local27.txt'])
        run(['./eight','bands.txt','eight.txt'])
        run(['./transfer','bands.txt','local27.txt','weights.txt','eight.txt'])
    def boxes():
        run(['./forcing','bands.txt','good.txt','box.txt'])
        run(['./box_transfer','bands.txt','box.txt','triples.txt','matrix.txt'])
    def norms():
        run(['./power','bands.txt','norms.txt'])
    def exits():
        run(['./edge_boxes','bands.txt','edge-boxes.txt'])
        run(['./exits','bands.txt','exits.txt'])
    with ThreadPoolExecutor(max_workers=3) as pool:
        futures=[pool.submit(stage) for stage in (norms,exits,mixed,boxes)]
        for future in futures: future.result()
    run(['./contraction','bands.txt','box.txt','triples.txt','norms.txt','edge-boxes.txt','spectral.joint'])
    run([sys.executable,'-B',ROOT/'ranks.py','.','ranks.txt','exits.txt'])
    actual=subprocess.check_output(['./direct','bands.txt','box.txt','norms.txt','edge-boxes.txt'],cwd=work,text=True)
    actual+=subprocess.check_output([sys.executable,'-B',ROOT/'certificate.py','.',ROOT/'dual.txt'],cwd=work,text=True)
    print(actual,end='',flush=True)
    if actual!=(ROOT/'expected.txt').read_text(): raise ValueError('result mismatch')


if __name__=='__main__':
    with TemporaryDirectory() as work: verify(Path(work))
