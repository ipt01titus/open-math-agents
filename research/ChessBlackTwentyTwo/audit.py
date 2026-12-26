#!/usr/bin/env python3
"""Check archived solver runs, legal histories, and complete losing trees.
This is a data audit, not a proof of the C++ engine or an H2 certificate."""
from pathlib import Path
from collections import Counter
import csv,json,re,sys,os
from concurrent.futures import ProcessPoolExecutor
import chess
P=Path(__file__).resolve().parent
L=P/'logs'
def records(d):
    rows={}
    for f in sorted((L/'records').glob(d+'-*.tsv')):
        for r in csv.DictReader(f.open(),delimiter='\t'):
            for k in ('id','d','q'):r[k]=int(r[k])
            if r['source']:r['source']=int(r['source'])
            r['history']=r['history'].split()
            assert r['id'] not in rows
            rows[r['id']]=r
    return rows
def replay(r):
    b=chess.Board();d=q=0
    for u in r['history']:
        assert not b.is_game_over(claim_draw=False)
        if not b.turn:assert not b.can_claim_draw()
        m=chess.Move.from_uci(u)
        assert b.is_legal(m)
        if b.turn and m.to_square>=32:
            d+=1;q+=b.is_capture(m)
        b.push(m)
    assert b.fen()==r['fen'] and d==2 and q==2 and b.turn
    assert (r['d'],r['q'])==(4,2)
    if r['queen']:assert b.piece_at(chess.parse_square(r['queen']))==chess.Piece(chess.QUEEN,True)
    if r['reply']:assert r['history'][-1]==r['reply']
    return r['id']
def results(d,kind='case'):
    rows={}
    for x in (L/(d+'.log')).read_text().splitlines():
        if not x.startswith(kind+' '):continue
        r=x.split()
        if kind=='warm':
            if r[2]!='0':continue
            i=int(r[1]);v=r[3];c=int(r[7]);n=int(r[5]);m='-'
        else:
            i=int(r[1]);v=r[6];m=r[7];n=int(r[9]);c=int(r[11])
            assert (int(r[3]),int(r[4]))==(4,2)
        assert i not in rows;rows[i]=(v,m,n,c)
    return rows
def fullsafe(rows,ids):
    assert set(rows)==set(ids)
    assert all(v=='SAFE' and c==0 for v,m,n,c in rows.values())
def walk(b,t,d,q,w):
    if b.is_checkmate():
        assert not b.turn and not t
        return 1
    assert not b.turn and d>0 and not b.is_game_over(claim_draw=False)
    assert not b.can_claim_draw()
    assert set(t)=={m.uci() for m in b.legal_moves}
    n=1
    for u,sub in t.items():
        b.push_uci(u)
        assert not b.is_game_over(claim_draw=False) and len(sub)==1
        u,t2=next(iter(sub.items()))
        m=chess.Move.from_uci(u)
        assert b.is_legal(m)
        l=int(m.to_square>=32);c=int(l and b.is_capture(m));z=1-l
        assert c<=q and z<=w
        b.push(m);n+=1+walk(b,t2,d-l,q-c,w-z)
        b.pop();b.pop()
    return n
def main():
    fixed,broad,varied=[records(d) for d in ('fixed','broad','varied')]
    assert (len(fixed),len(broad),len(varied))==(198,353,405)
    counts=Counter(r['queen'] for r in varied.values())
    assert len(counts)==27 and set(counts.values())=={15}
    ids={int(i) for i in json.loads((L/'legal.json').read_text())}
    assert len(ids)==66
    assert set(r['source'] for r in fixed.values())==ids
    old={r['id']:r for f in (P.parent/'ChessBlackTwentyOne/logs/targets').glob('samples-*.json') for r in json.loads(f.read_text())}
    for i in ids:
        b=chess.Board()
        for u in old[i]['history'][:-2]:b.push_uci(u)
        replies={m.uci() for m in b.legal_moves}
        assert replies=={'c6b8','c6d8','d7c8','d7d8'}
        rr=[r for r in fixed.values() if r['source']==i]
        assert {r['reply'] for r in rr}==replies-{'c6d8'}
        for r in rr:
            assert r['history']==[m.uci() for m in b.move_stack]+[r['reply']]
            if r['reply']=='c6b8':
                z=b.copy();z.push_uci(r['reply']);z.push_uci('b3b8');assert z.is_checkmate()
    print('66 legal predecessor reply sets; 66 immediate Nxb8 refutations',flush=True)
    r0=results('w2');r1=results('warm2');r2=results('warm2more')
    repairs={i:r for group in (r0,r1,r2) for i,r in group.items() if r[0]=='SAFE'}
    fullsafe(repairs,ids);fullsafe(results('full2'),ids)
    choices=Counter(v[1] for v in repairs.values())
    print('66/66 W2 adaptive repairs;',choices,'visits',sum(v[2] for v in repairs.values()),flush=True)
    f=results('fixed');w0=results('fixed','warm');assert set(f)==set(w0)==set(fixed)
    for r in (f,w0):
        assert all(v!='UNKNOWN' and cuts==0 for v,m,n,cuts in r.values())
        groups={reply:Counter(r[i][0] for i,a in fixed.items() if a['reply']==reply) for reply in ['c6b8','d7c8','d7d8']}
        assert groups=={'c6b8':{'WIN':66},'d7c8':{'WIN':16,'SAFE':50},'d7d8':{'SAFE':66}}
        print('Fixed reply counts:',groups,flush=True)
    fullsafe(results('qd8w2'),{i for i,r in fixed.items() if r['reply']=='d7d8'})
    for a,d in [(broad,'broad'),(varied,'varied')]:
        fullsafe(results(d),a)
        if (L/(d+'1.log')).exists():fullsafe(results(d+'1'),a)
        print(d,len(a),'SAFE with W=0 and W=1',flush=True)
    ws=json.loads((L/'Qc8Witnesses.json').read_text())
    bad={i for i,r in fixed.items() if r['reply']=='d7c8' and w0[i][0]=='WIN'}
    assert {t['id'] for t in ws}==bad
    for t in ws:
        a=fixed[t['id']];assert t['fen']==a['fen']
        b=chess.Board()
        for u in a['history']:b.push_uci(u)
        m=chess.Move.from_uci(t['first']);assert b.is_legal(m) and m.to_square>=32
        c=int(b.is_capture(m));b.push(m)
        assert walk(b,t['tree'],3,2-c,0)+1==t['summary']['nodes']
    assert {int(x) for x in re.findall(r'case (\d+) true', (L/'Nd8LeanReplay.log').read_text())}==ids
    assert {int(x) for x in re.findall(r'case (\d+) true', (L/'Qc8LeanReplay.log').read_text())}==bad
    assert {int(x) for x in re.findall(r'nxb_fail(\d+)\b', (L/'Nxb8LeanProofs.log').read_text())}==ids
    for f in ['LeanTheorems.log','Nxb8LeanProofs.log','Nd8LeanReplay.log','Qc8LeanReplay.log']:
        assert not re.search(r'sorryAx|\berror:',(L/f).read_text())
    print('82 exact-rule Lean mate tree replays; 66 kernel Nxb8 refutations; sixteen Qc8 trees independently complete',flush=True)
    if '--fast' not in sys.argv:
        with ProcessPoolExecutor(max_workers=min(6,os.cpu_count() or 1)) as ex:
            assert len(list(ex.map(replay,[*fixed.values(),*broad.values(),*varied.values()],chunksize=12)))==956
        print('All 956 histories replayed legally with draw checks; two landings and two captures before the root.',flush=True)
    print('PASS: finite/conditional computations only, not universal H2.',flush=True)
if __name__=='__main__':main()
