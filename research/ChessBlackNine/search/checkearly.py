"""Re-enumerate the first landing prefixes with python-chess and validate the passed lists."""
from collections import Counter
from pathlib import Path
import sys
import chess

all_first={2:{},3:{}}
labels={}

def walk(b,j):
    for m in list(b.generate_legal_moves()):
        if m.to_square>=32:
            uci=' '.join(x.uci() for x in b.move_stack+[m])
            assert uci not in all_first[j]
            all_first[j][uci]=(b.san(m),b.is_capture(m))
            labels[uci]=chess.piece_symbol(b.piece_type_at(m.from_square)).upper()+chess.square_name(m.to_square)
        elif j<3:
            b.push(m)
            b.push_uci(['b8c6','d7d6'][j-1])
            walk(b,j+1)
            b.pop()
            b.pop()

walk(chess.Board(),1)
assert [len(all_first[n]) for n in (2,3)]==[24,1006]

def check(file,n):
    lines=Path(file).read_text().splitlines()
    summary=lines.pop()
    cert=set(lines)
    assert len(cert)==len(lines) and cert<=all_first[n].keys()
    hits=sum(all_first[n][p][1] for p in cert)
    total=len(all_first[n])
    assert summary==f'Turn {n}, total histories {total}, two captures proved {len(lines)}, of which first hits {hits}'
    nd5={p for p,(san,_) in all_first[n].items() if san=='Nd5'}
    assert len(nd5)==(1 if n==2 else 35) and nd5<=cert
    assert (len(lines),hits)==((9,0) if n==2 else (659,27))
    print('Turn',n,'distinct legal first landings',len(lines),'of',total,'captures',hits,'Nd5',len(nd5),'PASS')
    left=Counter(san for p,(san,_) in all_first[n].items() if p not in cert)
    print('Other prefixes',sum(left.values()),sorted(left.items(),key=lambda x:(-x[1],x[0]))[:4])

    return cert

root=Path(__file__).resolve().parents[1]/'logs'
def lines(name):
    data=(root/(name+'.log')).read_text().splitlines()
    assert data and all(line.endswith('PASS') for line in data)
    return data

solved={n:check(root/f'early{n}.log',n) for n in (2,3)}
def cover(n,label,count):
    group={k for k in all_first[n] if labels[k]==label}
    assert group and len(group)==int(count),(label,len(group),count)
    solved[n]|=group

def report(note):
    print(note,*(len(solved[n]) for n in (2,3)))
report('Cumulative distinct prefixes on turns 2 and 3, direct')
groups=set()
for line in lines('groups'):
    n,label,count,*rest=line.split()
    cover(int(n),label,count)
    groups.add((int(n),label))
report('After groups')
for line in lines('take'):
    label,count,*rest=line.split()
    cover(3,label,count)
report('After take')
assert 'First on turn 2: 1, on turn 3: 112,' in lines('fh5')[0]
cover(2,'Ph5',1)
targets={k for k in all_first[3] if labels[k][1:]=='h5'}
assert len(targets)==112 and not any(all_first[3][k][1] for k in targets)
solved[3]|=targets
report('After h5')
assert 'Histories 2,' in lines('c6')[0]
for f in ('a6','b5'):
    assert (3,'B'+f) in groups
    assert 'First on turn 2: 2, on turn 3: 75,' in lines('d'+f)[0]
    cover(2,'B'+f,2)
report('After early bishops')
# Check the exceptional third moves separately on the legal move tree.
third=Counter()
for prefix in all_first[2]:
    b=chess.Board()
    first=labels[prefix]
    for move in prefix.split()+['d7d6']:
        b.push_uci(move)
    for m in list(b.generate_legal_moves()):
        if m.to_square<32: continue
        name=chess.piece_symbol(b.piece_type_at(m.from_square)).upper()+chess.square_name(m.to_square)
        if chess.square_name(m.from_square)==first[1:]:
            third[first+name[1:]]+=1
        if {first,name}=={'Qh5','Pe5'}:
            third['centre']+=1
            b.push(m)
            assert b.parse_uci('c8e6') in b.legal_moves
            b.pop()
assert third['Bb5c6']==third['centre']==2
rec={}
for line in lines('recapture'):
    name,num,steps,last=line.split()
    rec[name]=int(num)
    if len(name)==3:cover(3,name,num)
    else:assert third[name]==int(num)
assert 'both orders' in lines('centre')[0]
report('After recapture')
for line in lines('transfer'):
    name,rest=line.split('. ',1)
    count=int(rest.split(',')[0].split()[-1])
    assert (3,name) in groups or name=='Qh5'
    need={'Ne5':['Ne5d7','Ne5g6'],'Pg5':['Pg5g6'],'Qh5':['Qh5f7']}
    assert all(x in rec for x in need.get(name,[]))
    cover(2,name,count)
report('After transfer')
for n in (2,3):
    left=sorted(all_first[n].keys()-solved[n])
    for p in left:print('Missing',n,labels[p],p)
    print('Turn',n,'covered',len(solved[n]),'of',len(all_first[n]),'remaining',len(left))
    assert not left
print('All 1030 early first-landing histories covered, PASS')
