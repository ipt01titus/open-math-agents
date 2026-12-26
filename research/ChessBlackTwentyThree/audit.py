#!/usr/bin/env python3
"""Regenerate exact input cases, check all recorded counts and replay
every archived negative witness independently of the C++ chess engine.
Positive finite graph replay is performed separately in Lean.
"""
from pathlib import Path
import tempfile,sys,subprocess,csv,json,hashlib,shutil,collections
P=Path(__file__).resolve().parent
L=P/'logs'
sys.path.insert(0,str(P/'experiments'))
from trade_witnesses import validate
# Use subprocess for generators; avoid collision of audit module names.
def rows(fam):
 r={}
 for f in sorted((L/fam).glob('cases-*.tsv')):
  for x in csv.DictReader(f.open(),delimiter='\t'):
   i=int(x['id']);assert i not in r
   r[i]=(x['value'],int(x['visits']),int(x['cuts']))
 return r
def generate(p,name,*args):
 subprocess.run([sys.executable,str(P/'experiments'/name),*map(str,args)],check=True)
def regenerate(p):
 p=Path(p)
 rs={}
 for fam in ['trade','trade-broad','trade-varied']:
  generate(p,'trade_samples.py',p/fam,{'trade':'fixed','trade-broad':'broad','trade-varied':'varied'}[fam])
  shutil.copyfile(L/fam/'witnesses.json',p/fam/'witnesses.json')
  rep='repairs' if fam=='trade' else 'repairs-'+fam
  generate(p,'repair_samples.py',p/fam,p/rep)
 generate(p,'common_repair.py',p)
 for fam in ['trade','trade-broad','trade-varied','repairs','repairs-trade-broad','repairs-trade-varied','common2']:
  f=p/fam/'records.json'
  assert hashlib.sha256(f.read_bytes()).hexdigest()==(L/fam/'record-sha256.txt').read_text().strip(),fam
  rs[fam]={r['id']:r for r in json.loads(f.read_text())}
 rs['common1']=rs['common2']
 rs['trade1']={i:rs['trade'][i] for i,v in rows('trade').items() if v[0]=='SAFE'}
 rs['repair2']={i:r for i,r in rs['repairs'].items() if r['reply'] in ['e6b3','d8c8']}
 # Reuse the exact previous Qd8 roots, no new random sampling.
 code="import json,sys;sys.path.insert(0,sys.argv[1]);from audit import records,results;r=records('fixed');print(json.dumps([r[i] for i in sorted(results('qd8w2'))]))"
 z=subprocess.check_output([sys.executable,'-c',code,str(P.parent/'ChessBlackTwentyTwo')],text=True)
 rs['w3']={r['id']:r for r in json.loads(z)}
 return rs
def audit(p):
 rs=regenerate(p);summary=json.loads((L/'summary.json').read_text())
 traces=set()
 for line in (L/'LeanTraces.log').read_text().splitlines():
  if line.startswith('case '):
   _,fam,i,b=line.split()
   assert b=='true'
   traces.add((fam,int(i)))
 for fam,s in summary.items():
  rr=rows(fam)
  assert set(rr)<=set(rs[fam]),fam
  if fam not in ['w3','common1','common2']:assert set(rr)==set(rs[fam]),fam
  assert dict(collections.Counter(v[0] for v in rr.values()))==s['counts']
  assert sum(v[1] for v in rr.values())==s['visits']
  assert sum(v[2] for v in rr.values())==s['cuts']
  # Cutoffs are explicitly UNKNOWN, or in a search with a separately
  # decisive branch only when the producer proved that result.
  if fam not in ['w3','common1','common2']:assert all(v[2]==0 and v[0]!='UNKNOWN' for v in rr.values())
  f=L/fam/'witnesses.json'
  if f.exists():
   ws=json.loads(f.read_text())
   assert {w['id'] for w in ws}=={i for i,v in rr.items() if v[0]=='WIN'}
   for w in ws:
    r=rs[fam][w['id']]
    assert r['fen']==w['fen']
    assert validate(r,{w['first']:w['tree']})==w['summary'],(fam,w['id'])
    if fam.startswith('repairs'):assert (fam,w['id']) in traces
  print(fam,len(rr),'of',len(rs[fam]),s['counts'],'verified',flush=True)
 # Every refuted trade is in its corresponding complete alternative set.
 for src,rep in [('trade','repairs'),('trade-broad','repairs-trade-broad'),('trade-varied','repairs-trade-varied')]:
  bad={i for i,v in rows(src).items() if v[0]=='WIN'}
  assert bad=={r['source'] for r in rs[rep].values()}
  b=rows(rep)
  rr=[r for r in rs[rep].values() if r['reply']=='e6c8']
  assert {r['source'] for r in rr}==bad
  assert all(b[r['id']][0]=='SAFE' for r in rr)
 assert len(rs['common2'])==98
 for f in ['LeanCert.log','TradeMate.log','WhiteAttack.log']:
  assert 'sorryAx' not in (L/f).read_text() and 'error:' not in (L/f).read_text()
 assert 'ALL 431 ROWS VERIFIED' in (L/'PositiveReplay.log').read_text()
 print('complete reply sets and 98 common Bc8 repairs verified; trace cases:',len(traces),flush=True)
if __name__=='__main__':
 with tempfile.TemporaryDirectory() as t:audit(t)
