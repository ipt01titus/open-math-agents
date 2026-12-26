"""Audit the new ...Nd8 frontier; no uncompleted row is counted.

The source geometry and positive first black moves are independently
checked with python-chess. Recursive safety remains a C++ certificate.
"""
from pathlib import Path
import importlib.util
import chess
root=Path(__file__).resolve().parent
logs=root/'logs/nd8'
spec=importlib.util.spec_from_file_location('b7prior',root.parent/'ChessBlackSixteen/audit.py')
a=importlib.util.module_from_spec(spec);spec.loader.exec_module(a)
P,N,B,R,Q,K=a.P,a.N,a.B,a.R,a.Q,a.K
sq,put,cls,unit=a.sq,a.put,a.cls,a.unit

def rows(path):
    return [l.split() for l in path.read_text().splitlines() if l.strip()]
s=a.a.root_b7(R).after_white(*a.inside(0,1,R)).after_black(18,3)
required=s.events()
found={}
for l in rows(logs/'Direct-Nd8.log'):
    if l[0]!='next':continue
    key=tuple(map(int,l[1:5]));assert key not in found
    found[key]=(tuple(map(int,l[5:7])),l[7],int(l[8]))
assert set(required)<=set(found)
assert all(required[key]==found[key][0] for key in required)
passed={k for k,v in found.items() if v[1]=='PASS'}
assert len(found)==99 and len(passed)==83 and all(found[k][2]==0 for k in passed)
gaps=set(found)-passed
print('generic',len(passed),'/',len(found),'required',len(required),'PASS event coverage')

def outside_sources(event,obs):
    op,j,t,k=event
    assert op==2
    b=s.b.copy(stack=False);st=s.stock.copy()
    b.turn=chess.WHITE
    for i,c in obs.items():
        assert b.piece_at(sq(i)) is None;put(b,i,c)
        if unit(c):st[cls(c,i)]-=1;assert st[cls(c,i)]>=0
    sources=set()
    for i in range(32,64):
        if i in obs:
            if obs[i]!=k:continue
            add=False
        else:
            if i==33 and unit(k) or k==P and i>=56 or unit(k) and not st[cls(k,i)]:continue
            put(b,i,k);add=True
        if any(m.to_square==sq(t) for m in b.generate_pseudo_legal_moves(from_mask=1<<sq(i),to_mask=1<<sq(t))):
            sources.add(i)
        if add:b.remove_piece_at(sq(i))
    return sources

done=[]
for q in (38,47):
    obs0={49:P,41:R,32:B,q:Q}
    e={};r={}
    for path in sorted(logs.glob(f'nd8gap-*-{q}.log')):
        for l in rows(path):
            if l[0]=='event':
                assert int(l[1])==q
                key=tuple(map(int,l[2:6]));assert key in gaps and key not in e
                e[key]=(int(l[6]),int(l[7]),l[8])
            elif l[0]=='source':
                key=tuple(map(int,l[2:6]));src=int(l[6])
                assert key in gaps and (key,src) not in r
                r[key,src]=l[7:]
    for path in sorted((logs/'split').glob(f'{q}-*.log')):
        for l in rows(path):
            if l[0]=='source':
                key=tuple(map(int,l[2:6]));src=int(l[6])
                assert key in gaps and (key,src) not in r
                r[key,src]=l[7:]
    positive=set()
    for key in gaps:
        if key[0]!=2:continue
        targets=outside_sources(key,obs0)
        listed={src for k,src in r if k==key}
        assert listed<=targets,(q,key,targets,listed)
        if key in e:
            summary=e[key]
            assert targets==listed and len(targets)==summary[0]
        allgood=listed==targets
        for src in listed:
            z=r[key,src]
            if z[0]!='PASS' or z[3:5]!=['cuts','0']:
                allgood=False;continue
            obs=obs0.copy();obs.pop(src,None)
            denied=frozenset((i,c) for i in {33,src} for c in [N,B,R,Q])
            a.safe_observed(s.after_white(*key),list(obs.items()),int(z[1]),int(z[2]),denied)
        if allgood:positive.add(key)
    done.append(positive)
    print('queen',chess.square_name(sq(q)),'extra types proved or geometrically excluded',len(positive),'/',len(gaps),
          'open',sorted(gaps-positive))
closed=passed|(done[0]&done[1])
print('combined types',len(closed),'/',len(found),'conditional on either observed queen square')
print('independent first-response checks',a.checks)
