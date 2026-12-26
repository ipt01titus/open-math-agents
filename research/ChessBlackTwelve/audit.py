"""Independent python-chess checks of the finite frontiers and handoffs.
Does not certify the C++ local-game solver or the Lean chess rules.
Requires python-chess (tested chess 1.11.2). All square IDs in logs
use a8=0, whereas python-chess uses a1=0.
"""
import json
from pathlib import Path
from collections import Counter
import chess
root=Path(__file__).resolve().parent
logs=root/'logs'
spec=json.loads((root/'cases.json').read_text())
UP=chess.BB_ALL ^ 0xffffffff
DOWN=0xffffffff
opening=['b8c6','d7d6','c8e6','g8f6','d8d7']
square=lambda n:chess.square_name(n^56)
sq=lambda n:n^56
def load(name):
    return [l.split() for l in (logs/name).read_text().splitlines() if l.strip()]
def colour(s):
    return (chess.square_file(s)+chess.square_rank(s))%2

def safe_reply(b,uci,forgot=None):
    """The upper-only move is legal for every external arrangement:
    any white lower-rank pawn or king attack is also a queen attack;
    knights are checked separately. Lower occupancy only blocks rays."""
    b.turn=chess.BLACK
    m=chess.Move.from_uci(uci)
    assert b.is_legal(m),(b.fen(),uci)
    b.push(m)
    assert b.king(chess.BLACK)==chess.E8
    for s in list(chess.scan_forward(DOWN))+([] if forgot is None else [forgot]):
        assert not b.piece_at(s)
        for k in (chess.QUEEN,chess.KNIGHT):
            b.set_piece_at(s,chess.Piece(k,chess.WHITE))
            assert not b.is_attacked_by(chess.WHITE,chess.E8),(uci,s,k)
            b.remove_piece_at(s)
    b.turn=chess.WHITE
    b.clear_stack()

def setup(p,alt=2):
    b=chess.Board()
    for s in range(32):b.remove_piece_at(s)
    b.castling_rights=0
    for u in opening:safe_reply(b,u)
    if p:safe_reply(b,'a8'+square(alt))
    b.turn=chess.WHITE
    return b

def entries(b,first=None):
    ans=set()
    for s in range(32):
        assert not b.piece_at(s)
        for k in chess.PIECE_TYPES:
            if k==chess.PAWN and s<8:continue
            if first is not None and (first[1]==chess.QUEEN and k==chess.QUEEN or
                first[1]==chess.BISHOP and k==chess.BISHOP and colour(s)==colour(first[0])):continue
            b.set_piece_at(s,chess.Piece(k,chess.WHITE))
            for m in b.generate_pseudo_legal_moves(from_mask=1<<s,to_mask=UP):
                t=m.to_square
                if b.piece_type_at(t)==chess.KING:continue
                if k==chess.KING and b.is_attacked_by(chess.BLACK,t):continue
                assert not m.promotion
                ans.add((t^56,k-1))
            b.remove_piece_at(s)
    return ans

def post(b,t,i):
    a=b.copy()
    # a fabricated white occupant stands in place of the former black
    # victim, if any. This also covers a quiet first entry.
    a.set_piece_at(sq(t),chess.Piece(chess.QUEEN,chess.WHITE))
    safe_reply(a,square(i)+square(t))
    return a

def table(b,first=None):
    p=entries(b,first)
    return {t:sum(1 for s,k in p if s==t) for t,_ in p}

def check_split(log,b,t,i,n,p,k,stage,subset=None):
    data=load(log)
    bits=entries(b,None if k<0 else (sq(t),k+1))
    by=Counter(s for s,_ in bits)
    if subset is not None:by=Counter({u:by[u] for u in subset})
    seen={}
    gaps={}
    for row in data:
        if row[0]=='detail':
            if row[-1]=='OPEN':
                assert (int(row[2]),int(row[3])) in bits
                gaps[int(row[2]),int(row[3])]=1
            continue
        a,c,d,h,j,f,u,amount,gap=map(int,row[:-1])
        assert (a,c,d,h,j,f)==(t,i,n,p,k,stage)
        assert u not in seen and by[u]==amount
        assert row[-1]==('OPEN' if gap else 'PASS')
        seen[u]=gap
    assert set(seen)==set(by)
    return seen,gaps

def layer(log,b,t,i,n,p,kinds):
    rows=load(log)
    by=table(b)
    mask=sum(1<<k for k in kinds)
    seen=set();gap=0;summary=False
    for row in rows:
        if row[0]=='phase':
            if int(row[4])!=p:continue
            assert list(map(int,row[1:7]))==[t,i,n,p,0,32]
            assert row[7]=='gaps' and int(row[8])==gap;summary=True
            continue
        a,c,d,phase,u,all_,passed=map(int,row[:-1])
        if phase!=p:continue
        assert (a,c,d)==(t,i,n) and u in by and u not in seen
        assert all_==mask and passed&~mask==0
        assert row[-1]==('PASS' if passed==mask else 'OPEN')
        seen.add(u);gap|=all_&~passed
    assert summary and seen==set(by),(log,p,seen,set(by))
    return {k for k in kinds if not (gap>>k)&1}

def between(b,p,alt,forgot=None):
    if forgot is not None:b.remove_piece_at(forgot)
    s=[0,alt][p];t=[alt,0][p]
    safe_reply(b,square(s)+square(t),forgot)
    safe_reply(b,square(t)+square(s),forgot)

def late():
    for alt in (2,1):
        bases=[setup(p,alt) for p in (0,1)]
        pairs=[entries(b) for b in bases]
        kinds=[{t:{k for u,k in pairs[p] if u==t} for t,_ in pairs[p]} for p in (0,1)]
        done=[set(),set()]
        for p in (0,1):
            between(bases[p].copy(),p,alt)
        for c in spec['late']:
            if c['alt']!=alt:continue
            t,i,n,source=c['t'],c['i'],c['n'],c['log']
            for p in c.get('phases',[0,1]):
                b=bases[p].copy()
                kk=kinds[p][t]
                if c['type']=='layer':
                    a=post(b,t,i)
                    good=layer(source,a,t,i,n,p,kk)
                elif c['type']=='e6':
                    a=post(b,t,i)
                    z,_=check_split(source[p],a,t,i,n,p,-1,5)
                    assert {u for u,g in z.items() if g}=={20}
                    good=set()
                    for k,names in c['detail'].items():
                        k=int(k)
                        z,g=check_split(names[p],a,t,i,n,p,k,5,{20})
                        assert not any(z.values()) and not g
                        good.add(k)
                else:
                    good=kk if 'k' not in c else {c['k']}
                    assert good<=kk
                    if c['type']=='direct':
                        suffix=[str(p)]
                        if c.get('typed',False):suffix+=[str(c.get('k',-1))]
                        expected=[str(t),str(i)]+suffix+['5/'+str(n),'PASS']
                        assert expected in load(source),(source,expected)
                    elif c['type']=='switch':
                        assert load(source)==[[str(t),str(i),str(n),str(p),'-1','2','PASS']]
                        assert [str(t),'-2',str(p),'-1','5/'+str(n),'PASS'] in load(c['handoff'])
                    elif c['type']=='fixed':
                        expected=[str(t),str(i),str(n),str(p),str(c.get('k',-1)),str(c['kind']),'PASS']
                        assert expected in load(source)
                    else:raise AssertionError(c)
                assert n==4-(b.piece_at(sq(t)) is not None)
                for k in good:
                    actual=b.copy()
                    actual.set_piece_at(sq(t),chess.Piece(k+1,chess.WHITE))
                    assert i<0 or k!=5
                    if i>=0:
                        safe_reply(actual,square(i)+square(t))
                    elif i==-2:
                        safe_reply(actual,'g7g6')
                    elif c['type']=='switch':
                        safe_reply(actual,'c8b8')
                        actual.remove_piece_at(sq(t))
                        safe_reply(actual,'g7g6',sq(t))
                        other=setup(1,1)
                        safe_reply(other,'g7g6',sq(t))
                        assert actual.board_fen()==other.board_fen()
                    else:raise AssertionError(c)
                    if c['type']=='fixed':
                        if c['kind']==1:
                            # This certificate uses a different reversible
                            # cycle starting at a8 or c8.
                            s=0 if p==0 else alt
                            actual.remove_piece_at(sq(t))
                            safe_reply(actual,square(s)+'b8',sq(t))
                            safe_reply(actual,'b8'+square(s),sq(t))
                        elif c['kind']!=0:raise AssertionError(c)
                    else:between(actual,p,1 if c['type']=='switch' else c.get("postAlt",alt),sq(t) if i<0 else None)
                    done[p].add((t,k))
        print('Late common plan a8-'+square(alt))
        for p in (0,1):
            hit={x for x in pairs[p] if bases[p].piece_at(sq(x[0]))}
            print(' phase',p,'captures',len(done[p]&hit),'of',len(hit),
                'quiet',len(done[p]-hit),'of',len(pairs[p]-hit))
        # Count only same (target, type) with a certificate in BOTH phases.
        common=done[0]&done[1]
        hit={x for x in common if all(b.piece_at(sq(x[0])) for b in bases)}
        print(' both captures',len(hit),'quiet',len(common-hit))
        for t in sorted({s for s,k in common}):
            print(' ',square(t),''.join('PNBRQK'[k] for s,k in sorted(common) if s==t))
        if alt==2:
            assert len(hit)>=19
    print('Late frontier PASS')

def walk_first(b,turn,target,callback,j=1):
    if j<turn:
        for m in list(b.generate_legal_moves(to_mask=DOWN)):
            b.push(m)
            assert b.is_legal(chess.Move.from_uci(opening[j-1]))
            b.push_uci(opening[j-1])
            walk_first(b,turn,target,callback,j+1)
            b.pop();b.pop()
    else:
        for m in list(b.generate_legal_moves(to_mask=1<<sq(target))):
            assert b.is_capture(m)
            k=b.piece_type_at(m.from_square)-1
            b.push(m);callback(b,k);b.pop()

def fifth_f6():
    first=Counter();seconds=Counter();waits=Counter();exception=Counter()
    def callback(b,k):
        first[k]+=1
        b.push_uci('e7f6')
        for m in list(b.generate_legal_moves()):
            if m.to_square>=32:
                seconds[k]+=1
                x=b.piece_type_at(m.from_square)-1
                if m.to_square==chess.E6 and x in (1,3):exception[k,x]+=1
            else:
                waits[k]+=1
                b.push(m);b.push_uci('d8d7');b.pop();b.pop()
        b.pop()
    walk_first(chess.Board(),5,21,callback)
    assert sum(first.values())==11350 and sum(exception.values())==34
    b=setup(0)
    # Earlier stage: the queen has not yet moved to d7.
    safe_reply(b,'d7d8')
    b=post(b,21,12)
    z,g=check_split('G21-0--1.log',b,21,12,3,0,-1,4)
    assert {u:n for u,n in z.items() if n}=={20:2} and set(g)=={(20,1),(20,3)}
    for k in range(1,5):
        for x in (1,3):
            rows=load('ef'+str(k)+str(x)+'.log')
            assert rows[0]==list(map(str,['count',k,first[k],seconds[k],waits[k],exception[k,1],exception[k,3]]))
            n=exception[k,x]
            expected=['empty',str(k),str(x),'PASS']
            allowed=[expected] if n==0 else [
                ['local',str(k),str(x),str(n),'PASS'],
                ['exact',str(k),str(x),str(n),'of',str(n),'PASS']]
            assert rows[1] in allowed
    print('5th move, first f6 capture',sum(first.values()),'prefixes;',sum(seconds.values()),'second landings;',sum(waits.values()),'waits;',sum(exception.values()),'exactly closed exceptions PASS')

def fifth_others():
    # The d6 proof for N/R/Q is a board identity, not an additional
    # search: playing Qd8xd6 instead of Qd7xd6 gives the same state.
    # The bishop may use ...cxd6, then the separate gate if available.
    selected=spec['early5']
    mask=UP
    count=Counter()
    stage=setup(0)
    safe_reply(stage,'d7d8')
    for t,types in ((19,selected['d6']),(15,selected['h7'])):
        for k in types:
            a=stage.copy();a.set_piece_at(sq(t),chess.Piece(k+1,chess.WHITE))
            if t==19 and k!=2:
                assert load('d6-4-'+str(k)+'.log')==[['stage','4',str(k),'final','REF']]
                safe_reply(a,'d8d6')
                late=post(setup(0),19,11)
                assert a.board_fen()==late.board_fen()
            else:
                safe_reply(a,'c7d6' if t==19 else 'h8h7')
                file='gateD6B.log' if t==19 else 'early4-15.log'
                origin=10 if t==19 else 7
                key=2 if t==19 else -1
                assert load(file)==[list(map(str,[4,t,origin,key,j,'PASS'])) for j in (4,5,6)]
                safe_reply(a,'d8d7')
                late=post(setup(0),t,origin)
                assert a.board_fen()==late.board_fen()
                between(a,0,2)

    for c in selected.get('extra',[]):
        t,i,k=c['t'],c['i'],c['k']
        assert load(c['log'])==[list(map(str,[4,t,i,k,4,'PASS']))]
        if 'full' in c:assert load(c['full'])==[list(map(str,[4,t,i,k,j,'PASS'])) for j in (4,5,6)]
        a=stage.copy();a.set_piece_at(sq(t),chess.Piece(k+1,chess.WHITE))
        safe_reply(a,square(i)+square(t));safe_reply(a,'d8d7')
        assert a.board_fen()==post(setup(0),t,i).board_fen()
        between(a,0,2)

    def visit(b,j=1):
        if j<5:
            for m in list(b.generate_legal_moves(to_mask=DOWN)):
                b.push(m);b.push_uci(opening[j-1]);visit(b,j+1);b.pop();b.pop()
        else:
            for m in list(b.generate_legal_moves(to_mask=mask & b.occupied_co[chess.BLACK])):
                assert b.is_capture(m)
                t=m.to_square^56;k=b.piece_type_at(m.from_square)-1
                count[t,k]+=1
    visit(chess.Board())
    assert sum(v for (t,k),v in count.items() if t==19)==13033
    assert sum(v for (t,k),v in count.items() if t==15)==9950
    for t,types in ((19,selected['d6']),(15,selected['h7'])):
        n=sum(count[t,k] for k in types)
        total=sum(v for (s,k),v in count.items() if s==t)
        print('5th move, first',square(t),'capture',sorted((k,count[t,k]) for s,k in count if s==t),
              'verified',n,'of',total,'PASS')
    assert sum(count.values())==82986
    assert sum(v for (t,k),v in count.items() if t==21)==11350
    assert sum(v for (t,k),v in count.items() if t==14)==5206
    fifth=sum(v for (t,k),v in count.items() if t in (14,21) or t==19 and k in selected['d6'] or t==15 and k in selected['h7'])
    for c in selected.get('extra',[]):
        t,k=c['t'],c['k'];v=count[t,k];fifth+=v
        print('5th move, first',square(t),'capture', 'piece',k,'verified',v,'of',
            sum(v for (s,k),v in count.items() if s==t),'PASS')
    print('5th move, first capture all selected families',fifth,'of',sum(count.values()),'PASS')

def fourth_d6():
    assert load('d6-3-4.log')==[['stage','3','4','3','PASS'],['stage','3','4','final','REF']]
    b=setup(0)
    safe_reply(b,'d7d8');safe_reply(b,'f6g8')
    b.set_piece_at(chess.D6,chess.Piece(chess.QUEEN,chess.WHITE))
    safe_reply(b,'d8d6');safe_reply(b,'g8f6')
    assert b.board_fen()==post(setup(0),19,11).board_fen()
    first=Counter()
    def callback(b,k):
        first[k]+=1
        if k==4:b.push_uci('d8d6');b.pop()
    walk_first(chess.Board(),4,19,callback)
    assert sum(first.values())==308
    print('4th move, first d6 capture',sorted(first.items()),'Q verified',first[4],'of',sum(first.values()),'PASS')

def early():
    for case in spec.get('earlyhit',[]):
        turn,t,i,k,depth=case['args'];rows=load(case['log']);finish=case.get('finish',6)
        first=Counter();second=Counter();waits=Counter();last=Counter()
        plan=opening[:turn-1]+[square(i)+square(t)]+opening[turn-1:finish-1]
        def follow(b,j,who):
            for m in list(b.generate_legal_moves()):
                if m.to_square>=32:
                    second[j,who,m.to_square^56,b.piece_type_at(m.from_square)-1]+=1
                else:
                    waits[j]+=1
                    b.push(m);b.push_uci(plan[j-1])
                    if j==finish:last[who]+=1
                    else:follow(b,j+1,who)
                    b.pop();b.pop()
        def callback(b,who):
            if k>=0 and who!=k:return
            first[who]+=1
            b.push_uci(plan[turn-1]);follow(b,turn+1,who);b.pop()
        walk_first(chess.Board(),turn,t,callback)
        assert rows[0]==list(map(str,['first',turn,t,i,k,sum(first.values())]))
        assert rows[1:finish-turn+1]==[list(map(str,['stage',j,sum(v for q,v in second.items() if q[0]==j),waits[j]])) for j in range(turn+1,finish+1)]
        got={};got_last={}
        local=exact=0
        for line in rows:
            if line[0]=='group':
                key=tuple(map(int,line[1:5]));n=int(line[5])
                assert key not in got and line[-1] in ('LOCAL','EXACT')
                got[key]=n
                if line[-1]=='LOCAL':local+=n
                else:exact+=n
            if line[0]=='hold':
                assert line[-1] in ('REF','PASS')
                got_last[int(line[1])]=int(line[2])
        assert got==second and got_last==last
        assert rows[-1]==list(map(str,['result',sum(first.values()),local,exact,'PASS']))
        print('early capture',turn,square(t),sum(first.values()),'firsts',local,'local',exact,'exact PASS')

def prefix_counts():
    count=Counter()
    def visit(b,j=1):
        for m in b.generate_legal_moves(to_mask=UP & b.occupied_co[chess.BLACK]):
            assert b.is_capture(m)
            count[j,m.to_square^56,b.piece_type_at(m.from_square)-1]+=1
        if j<4:
            for m in list(b.generate_legal_moves(to_mask=DOWN)):
                b.push(m);b.push_uci(opening[j-1]);visit(b,j+1);b.pop();b.pop()
    visit(chess.Board())
    totals=[sum(v for q,v in count.items() if q[0]==j) for j in (1,2,3,4)]
    assert totals==[0,0,32,2002]
    assert not any(t==21 for j,t,k in count)
    covered=[]
    for j in (3,4):
        covered.append(sum(v for (n,t,k),v in count.items() if n==j and (
            t in (14,15) or t==19 and (j==3 and k==1 or j==4 and k==4))))
    assert covered==[10,511]
    print('3rd and 4th move, first captures',covered,totals[2:],'PASS')

if __name__=='__main__':
    late();fifth_f6();fifth_others();fourth_d6();early();prefix_counts()
