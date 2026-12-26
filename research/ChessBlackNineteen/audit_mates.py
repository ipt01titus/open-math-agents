"""Independently verify all complete forced-mate certificates with python-chess.

These certificates refute a fixed ...Qc8 choice, NOT Black's general H2.
"""
import json
from pathlib import Path
import chess
root=Path(__file__).resolve().parent
data=json.loads((root/'logs/ForcedMateTrees.json').read_text())
data.append(json.loads((root/'logs/ShortMate.json').read_text()))
assert len(data)==8 and len({r['id'] for r in data})==8
for r in data:
    b=chess.Board()
    d=q=0
    policy=['b8c6','d7d6','c8e6','g8f6','d8d7']
    h=r['history']
    assert h[-5:] in [['b4b7','a8b8','b7b8','d7c8','b8c8'],
                      ['b4b7','c8b8','b7b8','d7c8','b8c8']]
    assert h[1:10:2]==policy
    assert all(x in ('a8c8','c8a8') for x in h[11:-5:2])
    for m in h:
        assert not b.is_game_over(claim_draw=False)
        if not b.turn:
            assert not b.can_claim_draw()
        move=chess.Move.from_uci(m)
        assert b.is_legal(move),(b.fen(),m)
        if b.turn and move.to_square>=32:
            d+=1;q+=b.is_capture(move)
        b.push(move)
    assert b.fen()==r['fen'] and d+r['d']==6 and q+r['q']==4
    defend={};attack={}
    for l in r['tree']:
        a=l.split();p=tuple(a[2:-1]);assert a[1]=='root'
        if a[0]=='defend':
            assert p not in defend;defend[p]=int(a[-1])
        else:
            assert a[0]=='attack' and p not in attack;attack[p]=a[-1]
    seen_d=set();seen_a=set();leaves=[]
    def walk(p,d,q):
        assert d<=6 and q<=4 and b.is_valid() and not b.turn
        assert p in defend
        seen_d.add(p)
        moves=list(b.legal_moves)
        assert len(moves)==defend[p]
        if not moves:
            assert b.is_checkmate()
            leaves.append((d,q,len(p)))
            return
        assert not b.is_game_over(claim_draw=False) and not b.can_claim_draw()
        for m in moves:
            b.push(m)
            path=p+(m.uci(),);assert path in attack and not b.is_game_over(claim_draw=False)
            seen_a.add(path)
            z=chess.Move.from_uci(attack[path]);assert z.to_square>=32 and b.is_legal(z)
            c=b.is_capture(z);b.push(z);walk(path+(z.uci(),),d+1,q+c)
            b.pop();b.pop()
    walk((),d,q)
    assert seen_d==set(defend) and seen_a==set(attack)
    info=(len(leaves),max(x[0] for x in leaves),max(x[1] for x in leaves))
    if 'summary' in r:
        assert info==tuple(r['summary'][k] for k in ['leaves','max_landings','max_captures'])
    print('PASS',r['id'],'history',len(h),'black nodes',len(defend),'white nodes',len(attack),
          'mates',info[0],'max landings/captures',info[1],info[2])
print('all eight exact legal histories and complete forced-mate trees verified')
