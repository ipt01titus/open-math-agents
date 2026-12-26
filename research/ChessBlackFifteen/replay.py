"""Reproduce the two complete phase certificates from the published sources.

Needs g++, Python and python-chess. Run from any directory. The old
ChessBlack* research directories must be present in the parent directory.
Each phase may take a few minutes. --both additionally uses ALL_N.
"""
from pathlib import Path
import subprocess as sp
import tempfile
import sys
import importlib.util
root=Path(__file__).resolve().parent
repo=root.parent

def stable(s):
    return [l.split(' @ ')[0] for l in s.splitlines() if l.strip()]

def run():
    with tempfile.TemporaryDirectory(prefix='chess15-') as name:
        tmp=Path(name)
        inc=[f'-I{repo/f"ChessBlack{x}"/"search"}' for x in ('Fourteen','Thirteen','Twelve','Eleven','Ten','Nine','Five')]
        variants=[('Many',['-DMANY_INTRUDERS'])]
        if '--both' in sys.argv:variants.append(('All',['-DMANY_INTRUDERS','-DALL_N']))
        for suffix,mac in variants:
            bin=tmp/('departure'+suffix)
            sp.run(['g++','-std=c++17','-O3',*inc,*mac,str(root/'search'/'departure.cpp'),'-o',str(bin)],check=True)
            for rook,n in [(17,80),(9,83)]:
                out=sp.run([str(bin),str(rook),'40000000'],capture_output=True,text=True,check=True)
                lines=stable(out.stdout)
                assert lines[-1]==f'phase {n} 0',(rook,lines[-1])
                assert len(lines)==n+2 and all(' PASS ' in l for l in lines[1:-1])
                old=stable((root/'logs'/f'depart{suffix}-{rook}.log').read_text())
                assert lines==old,(suffix,rook,'different certificate rows')
                print(f'{suffix}, rook {rook}: {n} identical successful rows',flush=True)
    sp.run([sys.executable,str(root/'audit.py')],check=True)
if __name__=='__main__':run()
