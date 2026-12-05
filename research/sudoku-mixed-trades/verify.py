"""Rebuild every finite certificate from a checkout containing sudoku-bands."""
from pathlib import Path
from tempfile import TemporaryDirectory
import os
import subprocess
import sys

ROOT=Path(__file__).resolve().parent
SIBLING=ROOT.parent/'sudoku-bands'


def verify(w):
    def run(args,input_file=None,output_file=None):
        with (w/input_file if input_file else Path(os.devnull)).open('rb') as source:
            if output_file:
                with (w/output_file).open('wb') as dest:
                    subprocess.run(args,stdin=source,stdout=dest,cwd=w,check=True)
            else:
                subprocess.run(args,stdin=source,cwd=w,check=True)
    sources={'band_types':SIBLING,'triples':SIBLING,
             **{n:ROOT for n in ('local_counts','eight','transfer','forcing','low','check','box_transfer')}}
    for name,directory in sources.items():
        run([os.environ.get('CXX','g++'),'-std=c++20','-O3','-march=native',directory/(name+'.cpp'),'-o',name])
    run(['./band_types'],output_file='bands.txt')
    run(['./triples','fills.txt','triples.txt'])
    run(['./local_counts','bands.txt','27','local27.txt'])
    run(['./eight','bands.txt','eight.txt'])
    run(['./transfer','bands.txt','local27.txt','weights.txt','eight.txt'])
    run(['./forcing','bands.txt','good.txt','box.txt'])
    run(['./box_transfer','bands.txt','box.txt','triples.txt','matrix.txt'])
    run(['./low','bands.txt','low.txt'])
    run(['./check','bands.txt','local27.txt'],output_file='checks.out')
    stages=[('shape_bound',[]),('count',[]),('certificate',[ROOT/'dual.txt']),('witness_bounds',[])]
    actual=(w/'checks.out').read_text()
    for name,extra in stages:
        run([sys.executable,'-B',ROOT/(name+'.py'),'.',*extra],output_file=name+'.out')
        actual+=(w/(name+'.out')).read_text()
    print(actual,end='',flush=True)
    if actual!=(ROOT/'expected.txt').read_text():raise ValueError('certificate disagrees with expected.txt')


if __name__=='__main__':
    with TemporaryDirectory() as work:
        verify(Path(work))
