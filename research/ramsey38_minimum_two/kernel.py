"""Generate and run separate Lean kernel checks on the canonical support classes."""
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
import argparse, struct, subprocess as sp
def generate(root):
    cases=[]
    for p in sorted(root.glob('p[0-9]*')):
        if not p.is_dir():continue
        indexes={int(l.split()[0]) for l in (p/'selected.txt').read_text().splitlines()}
        stream=iter(t[0] for t in struct.iter_unpack('<I',(p/'trees.bin').read_bytes()))
        for i,s in enumerate((p/'instances.txt').read_text().splitlines()):
            n=next(stream);tr=[next(stream) for _ in range(n)]
            if i in indexes:cases.append((p.name,i,list(map(int,s.split())),tr))
    assert len(cases)==9813
    d=root/'kernel';d.mkdir(exist_ok=True)
    def line(p,i,s,t):return '(['+','.join(map(str,s))+'],['+','.join(map(str,t))+'])'
    files=[]
    block=[]
    cost=0
    def save(block):
        num=len(files)
        name='Cases%03d'%num
        f=d/(name+'.lean')
        f.write_text('import Certificate\nopen RamseyRowCertificate\nnamespace '+name+'\nset_option maxHeartbeats 0\nset_option maxRecDepth 32768\ndef certificates : List (List Nat × List Nat) := [\n'+',\n'.join(line(*v) for v in block)+'\n]\ntheorem checked : certificates.all validated = true := by decide +kernel\ntheorem ruled_out (p) (hp : p ∈ certificates) (G) (ht : Tri G) (hc : Compatible G (decode p.1)) : ¬ Hall G (decode p.1) := listed_excluded certificates checked p hp G ht hc\n#print axioms ruled_out\nend '+name+'\n')
        files.append(f)
    for v in cases:
        block.append(v);cost+=len(v[3])+3
        if cost>=700:save(block);block=[];cost=0
    if block:save(block)
    imports=''.join('import '+f.stem+'\n' for f in files)
    aggregate=d/'Complete.lean'
    terms=[f.stem+'.certificates' for f in files]
    join_lemma = '''private theorem joinChecked (a b : List (List Nat × List Nat))
    (ha : a.all validated = true) (hb : b.all validated = true) :
    (a ++ b).all validated = true := by
  rw [List.all_append, ha, hb]; rfl
'''
    check_proof = files[-1].stem + '.checked'
    for f in reversed(files[:-1]):
        check_proof = f'(joinChecked {f.stem}.certificates _ {f.stem}.checked {check_proof})'
    aggregate.write_text(imports+'import Necessary\nimport LowFacts\nopen RamseyRowCertificate\nnamespace RamseyCensus\nset_option maxRecDepth 32768\nset_option maxHeartbeats 0\ndef cases : List (List Nat × List Nat) := '+ ' ++ '.join(terms)+'\n'+join_lemma+'theorem checked : cases.all validated = true :=\n  '+check_proof+'\ntheorem closes (cover : HistogramCoverage cases) : OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H2_R1_H2_R1.H2 := closes_from_histograms cases checked cover\ntheorem closes_minimum_two (cover : HistogramCoverage cases) : OMA.R_RamseyNumbers_ramsey_number_three_eight_R3.H2 :=\n  OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H2_R1.main LowRamsey.solution\n    (OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H2_R1_H2_R1.main OMA.solution (closes cover))\ntheorem closes_ramsey_number (singleton : OMA.R_RamseyNumbers_ramsey_number_three_eight_R3.H1)\n    (cover : HistogramCoverage cases) : type_of% @RamseyNumbers.ramsey_number_three_eight :=\n  OMA.R_RamseyNumbers_ramsey_number_three_eight_R3.main singleton (closes_minimum_two cover)\n#print axioms closes_ramsey_number\nend RamseyCensus\n')
    return files
if __name__=='__main__':
    a=argparse.ArgumentParser();a.add_argument('root',type=Path);a.add_argument('--jobs',type=int,default=2);args=a.parse_args()
    files=generate(args.root)
    def run(f):
        log=f.with_suffix('.log')
        with log.open('w') as stream:rc=sp.run(['lean','-R',str(f.parent),'-o',str(f.with_suffix('.olean')),str(f)],stdout=stream,stderr=sp.STDOUT).returncode
        if rc or 'sorryAx' in log.read_text() or 'depends on axioms:' not in log.read_text():raise RuntimeError(str(log))
        print(f.stem,'checked',flush=True)
    print('chunks',len(files),flush=True)
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:list(pool.map(run,files))
