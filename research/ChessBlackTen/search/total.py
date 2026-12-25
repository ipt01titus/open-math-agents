"""Generate all first landings up to White turn five. Counts end there.
The f7 recapture and the exceptional branches of specific.cpp are
independently checked by actually playing their legal moves.
"""
from pathlib import Path
from collections import Counter
import chess
root=Path(__file__).resolve().parents[1]
def log(name):
    return (root/'logs'/(name+'.log')).read_text().splitlines()
board=chess.Board()
plan=['b8c6','d7d6','c8e6','g8f6','d8d7']
hit=Counter()
quiet=Counter()
types=Counter()
detail=Counter()
extra=Counter()
central=Counter()
hfour=Counter()
def quiet_reply(n,m,t):
    b=board
    reply={'b6':'c7b6','g6':'h7g6'}.get(t,'g8f6' if n==4 else 'd8d7')
    b.push(m)
    b.push_uci(reply)
    if n==4 and t in ('d5','e5','f5','h5'):
        for x in list(b.generate_legal_moves()):
            if t!='h5':
                if x.to_square in (chess.B7,chess.E6):
                    assert b.is_capture(x)
                    central[m.to_square^56,x.to_square^56]+=1
            elif x.to_square>=32:
                hfour[x.to_square^56]+=1
            else:
                hfour['exit' if x.from_square==chess.H5 else 'wait']+=1
    b.pop()
    b.pop()
def fseven(m):
    b=board
    k=chess.piece_symbol(b.piece_type_at(m.from_square)).upper()
    assert k in 'QR'
    b.push(m)
    b.push_uci('e6f7')
    detail[k,0]+=1
    for v in list(b.generate_legal_moves()):
        if v.to_square>=32:
            detail[k,1]+=1
            if (k=='Q' and v.to_square==chess.F7 and b.piece_type_at(v.from_square)==chess.BISHOP
                or k=='R' and v.to_square in (chess.A5,chess.H5) and b.piece_type_at(v.from_square)==chess.PAWN):
                extra[v.to_square^56]+=1
                b.push(v)
                b.push_uci('e8f7' if k=='Q' else 'g8f6')
                b.pop()
                b.pop()
            continue
        detail[k,2]+=1
        b.push(v)
        b.push_uci('g8f6')
        for z in list(b.generate_legal_moves()):
            if z.to_square>=32:
                detail[k,3]+=1
                if k=='Q' and z.to_square==chess.F6 and b.piece_type_at(z.from_square)==chess.KNIGHT:
                    extra[21]+=1
            else:
                detail[k,4]+=1
                b.push(z)
                b.push_uci('e7e6')
                b.pop()
                b.pop()
        b.pop()
        b.pop()
    b.pop()
    b.pop()

def walk(n):
    for m in list(board.generate_legal_moves()):
        if m.to_square>=32:
            t=chess.square_name(m.to_square)
            if board.is_capture(m):
                hit[n,t]+=1
                if n==4 and t=='f7':fseven(m)
            else:
                quiet[n,t]+=1
                if n>=4:quiet_reply(n,m,t)
                types[n,t,chess.piece_symbol(board.piece_type_at(m.from_square)).upper()]+=1
        elif n<5:
            board.push(m)
            board.push_uci(plan[n-1])
            walk(n+1)
            board.pop()
            board.pop()
walk(1)
for k in 'QR':
    a,b,c,d,e=[detail[k,i] for i in range(5)]
    assert log('finalf'+k)==[f'4.{k}xf7 Bxf7 {a} | {b} {c} | {d} {e} PASS']
    print(k+'xf7',a,b,c,d,e)
assert extra=={13:4,21:3,24:1,31:1}
for t,n in sorted(extra.items()):
    row,=log('spec'+str(t))
    assert row.startswith(f'{t} 1 {n} ') and row.endswith(' PASS')
print('Extra f7 branches',sorted(extra.items()),'PASS')
for n in range(2,6):
    print(n,'quiet',sorted((t,v) for (a,t),v in quiet.items() if a==n))
    print(n,'hit',sorted((t,v) for (a,t),v in hit.items() if a==n))
print('h5 on turn 5',sorted((k,v) for (a,t,k),v in types.items() if (a,t)==(5,'h5')))
assert sum(hit.values())==85020
assert sum(quiet.values())==898903
assert [sum(v for (a,t),v in hit.items() if a==n) for n in range(2,6)]==[0,32,2002,82986]
assert [sum(v for (a,t),v in (hit+quiet).items() if a==n) for n in range(2,6)]==[24,1006,32221,950672]
# The checking scripts audit each capture family separately.
assert log('strikecheck')[-1]=='Covered 32 of 32 first captures on White turn three'
for n in (4,5):
    assert log('countmid')[n-4]==f"{n} {sorted((t,v) for (a,t),v in hit.items() if a==n)} all first hits {sum(v for (a,t),v in hit.items() if a==n)}"
assert sum(hit[5,t] for t in ('a7','h7','d6'))==29981
prior=(root.parent/'ChessBlackNine'/'logs'/'three.log').read_text().splitlines()
assert [line for line in prior if line.startswith('4 ')]==['4 a7 3 capture PASS','4 h7 3 capture PASS','4 d6 4 capture PASS']
def target(t):return chess.square_name(t^56)
for u in (16,23,24,25,26,27,28,29,30):
    lines=log('late-'+('alt23' if u==23 else str(u)))
    assert lines==[f'Core {0xffffffff^(1<<u)}, R{r}, remaining 5/3, PASS' for r in ('a8','c8')]
    expected=f'{u} Nf6, Qd7 on wait, PASS'
    if u in (27,28,29):
        assert log('off'+str(u))==[f'{u} separate 20 9',expected]
        for v in (20,9):
            line,=log(f'ex{u}-{v}')
            assert line.startswith(f'{u} {v} 1 first {quiet[4,target(u)]} second {central[u,v]} nodes ') and line.endswith(' PASS')
    else:
        assert log('pre'+str(u))==[expected]
print('4th turn central first landings and immediate b7/e6 replies',sorted(central.items()),sum(central.values()),'PASS')
for u in (17,22):
    assert log(f'gate{u}')==[f'{u} {u-7} 4 Qd7 on wait, PASS']
assert hfour.pop('exit')==11363 and hfour.pop('wait')==78496
assert dict(hfour)=={int(a):int(b) for a,b in (line.split() for line in log('h4wait')[1:])}
assert log('h5gate')[-1]=='5.h5 Qd7 changes except e6, PASS'
assert len(log('h5gate'))==6 and 'PASS' in log('h5concrete')[0]
assert {t for a,t in quiet if a==5}=={target(u) for u in (16,17,22,23,*range(24,32))}
assert {t for a,t in quiet if a==4}=={target(u) for u in (16,17,21,22,23,*range(24,32))}
assert {int(line.split()[1]) for line in log('side4')}=={17,21,22}
print('First capture, turns 2-5',sum(hit.values()),'PASS')
print('All first arrivals on turns 4 and 5',sum(v for (a,t),v in (hit+quiet).items() if a>=4),'PASS')
