"""Audit immediate events after ...Qc8 for the residual stack.
Recompute the finite partition geometries and check concrete witness
legality; recursive PASS certificates are the external C++ tests.
"""
from pathlib import Path
import json
from collections import Counter
import prepare_direct as pd
import prepare_c6 as pc
from audit_wait import here,a,audit,P,N,B,R,Q,K,sq,chess,rows,verify as wait_verify,prior
import audit_late

def normalize(x):
    return json.loads(json.dumps(x))

def phase(s,p):
    gaps=[tuple(map(int,l[1:5])) for l in rows(p) if l[0]=='next' and l[7]=='OPEN']
    audit_late.phase(s,p,gaps)
    return set(gaps)

def load_groups(logs,prefix,data):
    x,y=pd.group(data)
    for n,z in [('Partitions',x),('Grouped',y)]:
        assert normalize(z)==json.loads((logs/(prefix+n+'.json')).read_text())
    return x,y

def deny(r):
    return {(x,k) for x in r['empty'] for k in (N,B,R,Q)}

def positive(s,logpaths,rr):
    ok=set()
    for path in logpaths:
        for l in rows(path):
            assert l[0]=='direct'
            i=int(l[1]);r=rr[i];v=s.after_white(*r['ev'])
            assert tuple(map(int,l[2:8]))==(*r['ev'],v.d,v.q)
            assert l[8] in ('PASS','OPEN')
            if l[8]=='PASS':
                audit.safe_observed(v,r['known'],*map(int,l[9:11]),deny(r))
                ok.add(i)
    return ok

def group_proof(s,x,y,logs,glob,extra=()):
    pg=positive(s,sorted(logs.glob(glob)),{r['id']:r for r in y})
    pg.update(extra)
    px=set()
    for r in y:
        for i in r['ids']:
            c=x[i]
            assert r['known']==c['known'] and r['ev']==c['ev']
            assert set(r['empty'])<=set(c['empty'])
            if r['id'] in pg:px.add(i)
    return pg,px

def qwait_after_direct(s,logs,x):
    # Both orders end with the identical black shell and inner arrivals.
    # After Qxc6, precisely the following original observations remain.
    assert {tuple(r['known']) for r in x if r['ev']==a.ent(18,Q)}=={
         ((32,B),(41,R),(49,P)),((41,R),(49,P))}
    ws=s.after_white(*a.ent(18,Q)).after_black(4,3)
    ws2=s.after_black(4,3).after_white(*a.ent(18,Q))
    assert (ws.b.board_fen(),ws.w,ws.stock,ws.d,ws.q)==(ws2.b.board_fen(),ws2.w,ws2.stock,ws2.d,ws2.q)
    # If the bishop a4 survived, b3 and b2 block it and the pawn
    # respectively. With Qa4->c6 the pawn is still blocked.
    for ba in (True,False):
        b=chess.Board(None);b.turn=True
        for i,k in [(49,P),(41,R)]+([(32,B)] if ba else []):a.put(b,i,k)
        for i in [49]+([32] if ba else []):
            assert not list(b.generate_pseudo_legal_moves(from_mask=1<<sq(i),to_mask=0xffffffff))
        assert {m.to_square^56 for m in b.generate_pseudo_legal_moves(from_mask=1<<sq(41),to_mask=0xffffffff)}=={33,40,*range(42,48)}
    g=json.loads((logs/'WaitGrouped.json').read_text())
    expect=[(0,[(32,B),(33,R),(49,P)],[41]),
            (1,[(32,B),(41,R),(49,P)],[]),
            (3,[(33,R),(49,P)],[32,41]),
            (4,[(41,R),(49,P)],[32])]
    for i,known,empty in expect:
        assert g[i]['t']==18 and g[i]['k']==Q and g[i]['known']==normalize(known) and g[i]['empty']==empty
    # Rook moved to rank 3 (from b3): these old tests do not depend
    # on whether the bishop a4 survived or what is on a4 now.
    for t in (40,*range(42,48)):
        l=rows(prior/f'KingWait-Qc6-R{t}.log')[0]
        assert l[:5]==['waitobserved','18','4',str(t),str(R)] and l[8]=='PASS'
        audit.safe_observed(ws,[(49,P),(t,R)],*map(int,l[9:11]))
    # When Qa4 moved away and Rb3 stays: an exterior knight on a4 is
    # the only extra material-limited case, since Q is now c6 and one
    # rook is b8. A bishop on a4 is group 1; pawn/king/none use group 4.
    assert ws.stock[ a.cls(Q,32)]==0 and ws.stock[a.cls(R,41)]==1
    r=rows(logs/'ExtraQWait.log')[0]
    assert r[:7]==['partition','15','18','4',str(ws.d),str(ws.q),'PASS']
    assert rows(logs/'ExtraQWait.txt')==[['15','18','4','3','0','32','1','41','3','49','0']]
    audit.safe_observed(ws,[(32,N),(41,R),(49,P)],*map(int,r[7:9]))
    print('Qxc6 ...Kd8: the unchanged-core wait is covered by prior source groups + Na4 observation')

def verify(logs=here/'logs'):
    wait_verify(logs)
    s=a.root_b7(R).after_white(*a.inside(0,1,R)).after_black(11,2)
    gaps=phase(s,logs/'Direct-Qc8.log')
    assert a.wait() in gaps and len(gaps)==13
    x,y=load_groups(logs,'Direct',pd.cases(logs/'Direct-Qc8.log'))
    # Old observed subcertificates are reusable with a subset of our
    # exact observations and a weaker denial set (b4 alone).
    ref={}
    for r in y:
        known=dict(r['known'])
        if set(known)!={32,41,49} or 33 not in r['empty']:continue
        pin,heavy=known[32],known[41]
        f=here.parent/'ChessBlackSeventeen/experiments'/f'Qc8-stack-{heavy}-{pin}.log'
        for l in rows(f):
            if l[0]=='source' and tuple(map(int,l[2:6]))==r['ev'] and l[6:8]==['-1','PASS']:
                assert r['ev'][0]==2
                audit.safe_observed(s.after_white(*r['ev']),r['known'],*map(int,l[8:10]),{(33,k) for k in (N,B,R,Q)})
                ref[r['id']]=f.name
    extra=set(ref)|positive(s,logs.glob('Nd5groupK.log'),{r['id']:r for r in y})
    extra|=positive(s,logs.glob('C6root*.log'),{r['id']:r for r in y})
    pg,px=group_proof(s,x,y,logs,'DGchunk??.log',extra)
    # A full exact source test can fill one of the still-open grouped
    # cases; it must cover its complete set of children to close it.
    exact=positive(s,logs.glob('Nd5exact.log'),{r['id']:r for r in x})
    px.update(exact)
    assert audit.sources(s,16,N)=={33}
    impossible={a.ent(16,N)}
    byevent={ev:{r['id'] for r in x if r['ev']==ev} for ev in gaps-{a.wait()}}
    assert {ev for ev,ids in byevent.items() if not ids}==impossible
    # Split the single unresolved Rxc8 group by all possible current
    # queen squares. This is exhaustive: a4,b3,b2 are occupied;
    # b4 was vacated by Rxb7. The queen has not entered the core.
    r=y[0];assert r['ev']==a.inside(0,2,R) and r['known']==((32,B),(41,R),(49,P))
    v=s.after_white(*r['ev'])
    assert v.stock[a.cls(Q,32)]==1
    qq=json.loads((logs/'DirectRxc8Q.json').read_text())
    qs=set(range(32,64))-{32,33,41,49}
    assert {row['id'] for row in qq}==qs
    for z in qq:
        assert tuple(z['ev'])==r['ev'] and z['empty']==[33]
        assert {tuple(a) for a in z['known']}==set(r['known'])|{(z['id'],Q)}
    qpass=positive(s,logs.glob('DQ[0-9].log'),{r['id']:r for r in qq})
    print('Rxc8 queen partition:',len(qpass),'/',len(qq),'open squares',[a.name(i) for i in sorted(qs-qpass)])
    if qpass==qs:px.update(r['ids'])
    # For Bxc6 and Qxc6, alternative response Kd8 followed by a
    # complete event table. Every labelled gap is refined separately.
    c6done=set()
    for typ,mode in ((B,3),(Q,4)):
        ev=a.ent(18,typ);v=s.after_white(*ev)
        for r in x:
            if r['ev']==ev:audit.safe_observed(v,r['known'],4,3,deny(r))
        v=v.after_black(4,3)
        cgaps=phase(v,logs/f'Direct-c6-{typ}-Kd8.log')
        cx,cy=load_groups(logs,f'C6-{typ}-',pc.refine(logs,typ))
        cpg,cpx=group_proof(v,cx,cy,logs,f'C6-{typ}-chunk*.log')
        cpx|=positive(v,logs.glob(f'C6-{typ}-exact.log'),{r['id']:r for r in cx})
        opened={e for e in cgaps-{a.wait()} if not {r['id'] for r in cx if r['ev']==e}<=cpx}
        if a.wait() in cgaps:
            assert typ==Q
            qwait_after_direct(s,logs,x)
        print('c6',typ,'direct refinement partitions',len(cpx),'/',len(cx),'remaining direct events',sorted(opened))
        if not opened:c6done.add(ev)
    # Alternative interposition with the c6 invader still present.
    # Python checks the abstract shell and Lean separately proves the
    # universal mate obstruction for ...Nd7 (BlockMate.lean).
    for typ in (B,Q):
        v=s.after_white(*a.ent(18,typ))
        b=v.b.copy(stack=False);b.turn=False
        assert {m.uci() for m in b.legal_moves}=={'e8d8','e6d7','f6d7'}
        for f in (20,21):
            z=v.after_black(f,11).after_white(*a.inside(0,2,R))
            z.b.turn=False
            assert z.b.is_checkmate()
    print('c6 interposition alternatives Bd7/Nd7: Rxc8 is checkmate in each shell')
    closed={ev for ev,ids in byevent.items() if ids<=px}|c6done|{a.wait()}
    assert closed<=gaps
    print('All event gaps:',len(gaps),'newly covered:',len(closed),'remaining:',sorted(gaps-closed))
    print('Complete immediate-or-wait event classes after Qc8:',91-len(gaps-closed),'/ 91')
    print('Immediate partitions covered at first reply:',len(px),'/',len(x),'(not counting c6 alternative)')
    return gaps-closed
if __name__=='__main__':verify()
