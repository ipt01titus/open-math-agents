"""Reproduce the census, replay the proofs, and optionally check the Lean tables."""
from pathlib import Path
import argparse, hashlib, itertools, json, os, shutil, subprocess as sp, sys, tempfile
src=Path(__file__).resolve().parent
def run(args, **kw):return sp.run([str(x) for x in args],check=True,**kw)
def profiles():
    for weight in (48,49):
        for count in range(1,8):
            for sizes in itertools.combinations_with_replacement(range(3,8),count):
                if 42+sum(k-2 for k in sizes)==weight:
                    yield ''.join(map(str,sizes))
def inner(out,repo,jobs):
    os.environ['LEAN_PATH']=str(out)+os.pathsep+str(out/'kernel')+os.pathsep+os.environ.get('LEAN_PATH','')
    root='RamseyNumbers.ramsey_number_three_eight.R3'
    child=root+'.H2.R1'
    deep=child+'.H2.R1'
    def compile_mod(f):
        run(['lean','-R',out,'-o',f.with_suffix('.olean'),f])
    (out/'OMAReductions').mkdir(exist_ok=True)
    for r in (root,child,deep):
        target=out/'OMAReductions'/('R_'+r.replace('.','_')+'.lean')
        shutil.copyfile(repo/'reductions'/(r+'.lean'),target)
        compile_mod(target)
    low=(repo/'proofs'/(child+'.H1.lean')).read_text().replace('RamseyPalette','LowRamseyPalette').replace('theorem OMA.solution','theorem LowRamsey.solution')
    (out/'LowFacts.lean').write_text(low)
    compile_mod(out/'LowFacts.lean')
    for mod in ('Certificate','Bridge','FrameFacts','Necessary','Profiles','Enumeration'):
        dest=out/(mod+'.lean')
        rhs=repo/'proofs'/(deep+'.H1.lean') if mod=='FrameFacts' else src/(mod+'.lean')
        shutil.copyfile(rhs,dest);compile_mod(dest)
    run([sys.executable,src/'kernel.py',out,'--jobs',str(jobs)])
    complete=out/'kernel'/'Complete.lean'
    run(['lean','-R',complete.parent,'-o',complete.with_suffix('.olean'),complete])
def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--out',required=True,type=Path,help='directory for generated files')
    parser.add_argument('--lean-project',type=Path,help='prepared pinned formal-conjectures checkout')
    parser.add_argument('--repo',type=Path,default=src.parent.parent,help='open-math-agents checkout containing all four PR files')
    parser.add_argument('--jobs',type=int,default=2)
    parser.add_argument('--inner',action='store_true',help=argparse.SUPPRESS)
    args=parser.parse_args();out=args.out.resolve();out.mkdir(parents=True,exist_ok=True)
    if args.inner:inner(out,args.repo.resolve(),args.jobs);return
    for prog,f in [('census','extend.cpp'),('branch','branch.cpp'),('independent','independent.cpp')]:
        run([os.environ.get('CXX','c++'),'-O3','-std=c++17',src/f,'-o',out/prog])
    for p in profiles():
        dest=out/('p'+p);dest.mkdir(exist_ok=True)
        with (dest/'stats').open('w') as fp:run([out/'census',p,dest/'instances.txt'],stdout=fp)
        with (dest/'tree.log').open('w') as fp:run([out/'branch',dest/'instances.txt',dest/'trees.bin'],stdout=fp,stderr=fp)
    run([out/'independent',out,*profiles()])
    run([sys.executable,src/'replay.py',out])
    expected=json.loads((src/'manifest.json').read_text())
    for name,digest in expected['files'].items():
        if hashlib.sha256((out/name).read_bytes()).hexdigest()!=digest:raise ValueError('digest mismatch in '+name)
    print('All files match the reference manifest.',flush=True)
    if args.lean_project:
        sp.run(['lake','env',sys.executable,str(src/'verify.py'),'--inner','--out',str(out),'--repo',str(args.repo.resolve()),'--jobs',str(args.jobs)],cwd=args.lean_project.resolve(),check=True)
if __name__=='__main__':main()
