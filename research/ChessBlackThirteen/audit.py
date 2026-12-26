"""Independent geometry and frontier audit (python-chess 1.11.2).
Does not reprove the recursive C++ search, nor identify the formal
chess abstraction with the actual Lean Game type.
"""
from pathlib import Path
from collections import Counter
import sys,os
import chess
root=Path(__file__).resolve().parent
logs=Path(os.environ.get('CHESS_LOGS',root/'logs'))
sys.path.insert(0,str(root.parent/'ChessBlackTwelve'))
import audit as old  # when executed as __main__, imports earlier audit.py
assert Path(old.__file__).resolve().parent==root.parent/'ChessBlackTwelve'
sq=lambda x:x^56
color=lambda x:((x>>3)^x)&1
P,N,B,R,Q,K=range(6)
original=Counter({(N,0):2,(R,0):2,(B,0):1,(B,1):1,(Q,0):1})
def cls(k,q):return (k,color(q) if k==B else 0)
def rows(name):return [a.split() for a in (logs/name).read_text().splitlines() if a.strip()]
def put(b,q,k,side=chess.WHITE):b.set_piece_at(sq(q),chess.Piece(k+1,side))
def move(b,i,t):
    b.turn=chess.BLACK
    m=chess.Move(sq(i),sq(t))
    assert b.is_pseudo_legal(m),(b.fen(),m.uci())
    b.push(m);b.clear_stack()
    b.turn=chess.BLACK
    return b
def simple(p,first,origin,kind,remove_target=None):
    b=old.setup(p)
    # First capture and recapture. Account for the exact captured type.
    put(b,first,kind);move(b,origin,first)
    if remove_target is not None:b.remove_piece_at(sq(remove_target))
    return b
def verify(b,dead,inner,watched,f,t):
    """Check witness geometry and one-move king safety for every
    single possible additional attacker. Adding other unspecified
    pieces can only block their attacks, not create new ones."""
    b=b.copy()
    stock=original.copy()
    for q,k in dead+inner+watched:
        if k not in (P,K):stock[cls(k,q)]-=1
    assert min(stock.values())>=0
    for q,k in inner+watched:
        assert not b.piece_at(sq(q)),(q,k)
        put(b,q,k)
    assert f>=0 and t>=0
    assert b.piece_at(sq(f)).color==chess.BLACK
    # Every square of a slider path must be in the known core;
    # if the move ends outside it is a trade for a known attacker.
    assert not (chess.between(sq(f),sq(t))&old.DOWN)
    if t>=32:assert any(q==t for q,k in watched)
    if b.piece_type_at(sq(f))==chess.PAWN and abs(t-f)==16:
        assert not any(24<=q<32 for q,k in inner)
    move(b,f,t)
    k=b.king(chess.BLACK)
    assert k is not None and not b.is_attacked_by(chess.WHITE,k),(b.fen(),f,t)
    count=0
    for q in range(32,64):
        if b.piece_at(sq(q)):continue
        for kind in (P,N,B,R,Q,K):
            if kind not in (P,K) and stock[cls(kind,q)]<=0:continue
            if kind==P and q>=56:continue
            put(b,q,kind)
            assert not b.is_attacked_by(chess.WHITE,k),(b.fen(),f,t,q,kind)
            b.remove_piece_at(sq(q));count+=1
    return count

def third_base(p):
    b=simple(p,20,13,R,20)
    put(b,20,N);move(b,11,20);b.remove_piece_at(sq(20))
    return b,[(20,R),(20,N)],[(20,Q)]

def check_second(files):
    witnesses=Counter();attacks=0;covered={}
    for file in files:
        rr=rows(file)
        seen=set();success=set();key=None
        for a in rr:
            if a[0]!='second':continue
            t,i,p,k,u,x,kind,q,dep=map(int,a[1:10])
            name=(t,i,p,k,u,x,kind);assert key is None or key==name;key=name
            assert q not in seen;seen.add(q)
            if a[10]!='PASS':continue
            success.add(q)
            f,to=map(int,a[11:13]);b=simple(p,t,i,k,u)
            attacks+=verify(b,[(t,k)],[(u,x)],[(q,kind)],f,to)
            witnesses[name]+=1
        if key is not None:covered.setdefault(key,set()).update(success)
    for k,qs in sorted(covered.items()):
        print('second',*k,'verified',len(qs),'of 32 exterior squares', 'FULL' if len(qs)==32 else 'PARTIAL')
    print('second root witnesses',sum(witnesses.values()),'individual additional attack checks',attacks)
    return covered

def check_third():
    # The White Q is the only interior man. The last knight, both
    # original bishops, and the last rook all still exist outside.
    goodn=set();goodb=set();goodpair=set();attacks=0;nr=0
    for file in ['third2-0-1.log','third2-0-2.log']:
        rr=rows(file);seen=set()
        for a in rr:
            if a[0]!='third':continue
            p,k,q,d=map(int,a[1:5]);assert p==0 and q not in seen;seen.add(q)
            if a[5]!='PASS':continue
            f,t=map(int,a[6:8])
            b,dead,inner=third_base(p);attacks+=verify(b,dead,inner,[(q,k)],f,t);nr+=1
            if k==N:goodn.add(q)
            if k==B and color(q)==0:goodb.add(q)
        assert seen==set(range(32,64))
    for file in ['pair-38-32.log','pair-38-47.log','pairT-36-32.log','pairT-36-38.log','pairT-36-47.log']:
        a=rows(file)[0]
        if a[5]!='PASS':continue
        p,n,s,d=map(int,a[1:5]);f,t=map(int,a[-2:])
        assert p==0 and color(s)==0
        b,dead,inner=third_base(p)
        attacks+=verify(b,dead,inner,[(n,N),(s,B)],f,t);nr+=1
        goodpair.add((n,s))
    allpairs={(n,b) for n in range(32,64) for b in range(32,64) if color(b)==0 and n!=b}
    bad={(n,b) for n,b in allpairs if n not in goodn and b not in goodb and (n,b) not in goodpair}
    assert not bad,bad
    print('third Qe6, phase Ra8: knight',len(goodn),'of 32; light bishop',len(goodb),'of 16; residual distinct pairs',len(goodpair),'of 5; all',len(allpairs),'distinct knight-bishop pairs covered PASS')
    print('third root witnesses',nr,'individual additional attack checks',attacks)

def bridge():
    for p in (0,1):
        a=rows('bridge-'+str(p)+'.log')
        assert a[0]==['wait',str(p),'PASS']
        assert a[-1]==['bridge',str(p),'77','1','ONE','GAP']
        assert [x for x in a if x[-1]=='OPEN']==[['event',str(p),'20','4','OPEN']]
        # Check the candidate initial reply and independent enumeration
        # of target/type events. The original C++ broad shortcuts are
        # recorded at the target level.
        b,dead,inner=third_base(p)
        # Reconstruct the black queen on e6 that the next Q might take.
        put(b,20,Q,chess.BLACK)
        # Original stock except the captured rook and knight; White
        # king/pawns unconstrained, no promotion yet. For all surviving
        # outsider types, verify every possible target has a log row.
        b.turn=chess.WHITE;full=old.entries(b);explicit={(int(x[2]),int(x[3])) for x in a if x[0]=='event'}
        generic={int(x[2]) for x in a if x[0]=='target'}
        # All six types were still available, hence every single
        # arrival enumerated by python-chess should be represented.
        assert all(t in generic or (t,k) in explicit for t,k in full)
        # Known immediate outer queen sources; actual obstacles or
        # pins may forbid still more such moves.
        ray=set()
        for q in range(32,64):
            put(b,q,Q)
            if b.attacks_mask(sq(q))&chess.BB_SQUARES[chess.E6]:ray.add(q)
            b.remove_piece_at(sq(q))
        assert ray=={34,36,38,41,44,47,48,52,60},ray
        print('phase',p,'wait + every third event except Qxe6 verified; 23 of 32 queen squares exclude that event geometrically')

def check_e6_complete():
    # Prior first-capture phase tests already cover every other
    # second target or invader. Confirm the exact open event.
    for p,file in enumerate(('seg20.log','seg20b.log')):
        a=old.load(file)
        assert [x for x in a if x[-1]=='OPEN']==[
            ['20','13','3',str(p),'-1','5','20','4','1','OPEN']]
    for name in ('D3.log','G20-1--1.log'):
        assert [x[1:4] for x in old.load(name) if x[0]=='detail' and x[-1]=='OPEN']==[
            ['3' if name=='D3.log' else '-1','20','1']]
    # Verify both rook wait phases after the first capture.
    for p in (0,1):
        a=simple(p,20,13,R)
        a.turn=chess.BLACK
        old.safe_reply(a,'a8c8' if p==0 else 'c8a8')
        b=simple(1-p,20,13,R)
        assert a.board_fen()==b.board_fen()
        verify(simple(p,20,13,R,20),[(20,R)],[(20,N)],[],11,20)
    # Phase c8: all q outside the 9-square ray use the direct bridge;
    # q=e4,g4 are handled by trading the f6 knight for the queen.
    # The seven remaining q allow a switch to Ra8.
    special={34,41,44,47,48,52,60}
    for q in special:
        b=simple(1,20,13,R,20)
        verify(b,[(20,R)],[(20,N)],[(q,Q)],2,0)
        b=simple(0,20,13,R,20)
        put(b,20,N);put(b,q,Q)
        assert not (b.attacks_mask(sq(q))&chess.BB_SQUARES[chess.G6])
    diagnostic=rows('diag2-0.log')
    assert set(tuple(x) for x in diagnostic[:-1])=={
        ('gap','0','enter','22','4'),('gap','0','enter','22','2'),('gap','0','enter','31','2')}
    assert diagnostic[-1][:6]==['done','0','87','3','wait','0']
    for t,files in ((22,['switch-22-2-4--1.log']),(31,['h5-'+str(q)+'.log' for q in sorted(special)])):
        good=set()
        for file in files:
            for a in rows(file):
                if a[0]!='switch' or a[6]!='PASS':continue
                dst,k,kind,q,dep=map(int,a[1:6])
                assert (dst,k,kind)==(t,B,Q)
                if q not in special:continue
                f,to=map(int,a[7:9])
                b=simple(0,20,13,R,20);b.remove_piece_at(sq(t))
                verify(b,[(20,R)],[(20,N),(t,B)],[(q,Q)],f,to)
                good.add(q)
        assert good==special,(t,good)
    # Exact exterior trade and return of the defender.
    for q in (36,38):
        aa=rows('tradeQtrace-'+str(q)+'.log')
        assert aa[-1]==['trade','21',str(q),'4','4','74','0','PASS']
        assert all(x[-1]=='PASS' for x in aa)
        assert {int(x[1]) for x in aa if x[0]=='trade_lost'}=={P,N,B,R,K}
        assert len([x for x in aa if x[0]=='trade_wait'])==1
        assert len([x for x in aa if x[0]=='trade_depart'])==1
        base=simple(1,20,13,R,20)
        verify(base,[(20,R)],[(20,N)],[(q,Q)],21,q)
        base.remove_piece_at(sq(21));put(base,q,N,chess.BLACK)
        # Enumerate local white move events independently, ignoring the
        # exterior knight (as done conservatively by the local search).
        virt=base.copy();virt.remove_piece_at(sq(q));put(virt,20,N)
        virt.turn=chess.WHITE
        required=set()
        for m in virt.generate_pseudo_legal_moves(from_mask=1<<sq(20),to_mask=old.UP):
            if virt.piece_type_at(m.to_square)!=chess.KING:
                required.add(('inside',m.to_square^56,N))
        for s in range(32,64):
            for k in (P,N,B,R,K):
                if k==P and s>=56:continue
                put(virt,s,k)
                for m in virt.generate_pseudo_legal_moves(from_mask=1<<sq(s),to_mask=old.UP):
                    t=m.to_square
                    if virt.piece_type_at(t)==chess.KING:continue
                    if k==K and virt.is_attacked_by(chess.BLACK,t):continue
                    assert not m.promotion
                    required.add(('enter',t^56,k))
                virt.remove_piece_at(sq(s))
        events=[x for x in aa if x[0]=='trade_event']
        assert len(events)==74
        got={(x[1],int(x[2]),int(x[3])) for x in events}
        assert required<=got,(q,required-got)
        returns=0
        for x in aa:
            choice=x[-2]
            if not choice.startswith('return_'):continue
            t=int(choice.split('_')[1]);b=base.copy()
            if x[0]=='trade_event':
                u,k=map(int,x[2:4]);b.remove_piece_at(sq(u))
                inside=[(u,k)] if x[1]=='inside' else [(20,N),(u,k)]
            elif x[0]=='trade_wait':inside=[(20,N)]
            elif x[0]=='trade_depart':inside=[]
            else:raise AssertionError(x)
            verify(b,[(20,R),(q,Q)],inside,[],q,t)
            returns+=1
        print('exterior queen trade',old.square(q),'74 local events / 5 loss types / wait / departure PASS;',returns,'return witnesses independently checked')
    print('late first Rxe6 ...fxe6, all second events and unlimited waits in both rook phases PASS')

def check_c6_complete():
    a=rows('diag2-1.log')
    assert a[0]==['gap','1','enter','1','3']
    assert a[1][:8]==['done','1','10','1','wait','1','cuts','0']
    # The only remaining third event after Rxb8 is the *other* Rxb8.
    b=simple(0,18,9,N)
    put(b,1,R);move(b,0,1);b.remove_piece_at(sq(1))
    good=set();checks=0
    for name in ['b8third-Q2.log']+['b8Q-'+str(q)+'.log' for q in (33,41,49,57)]:
        for x in rows(name):
            if x[0]!='b8third' or x[4]!='PASS':continue
            k,q,d=map(int,x[1:4]);assert k==Q
            f,t=map(int,x[5:7])
            checks+=verify(b,[(18,N),(1,R)],[(1,R)],[(q,Q)],f,t)
            good.add(q)
    assert good==set(range(32,64))
    for p in (0,1):
        a=simple(p,18,9,N);a.turn=chess.BLACK
        old.safe_reply(a,'a8c8' if p==0 else 'c8a8')
        assert a.board_fen()==simple(1-p,18,9,N).board_fen()
    print('third Rxb8: 32 of 32 queen squares; root attack checks',checks,'PASS')
    print('late first Nxc6 ...bxc6, all second events and unlimited waits both phases PASS')

def early_extensions():
    total=Counter()
    for prefix,t,standard_origin in (('earlyc6',18,9),('earlya7',8,18),('earlye6',20,13)):
        for path in sorted(logs.glob(prefix+'-*.log')):
            data=rows(path.name)
            if not data or data[-1][-1]!='PASS' or data[-1][0]!='result':continue
            turn,target,origin,k,n=map(int,data[0][1:])
            assert target==t
            i=origin
            assert i==standard_origin or (prefix=='earlya7' and i==0 and k==B)
            if prefix=='earlya7' and i==0:
                assert (root.parent/'ChessBlackTwelve/logs/alt-8-0-3-2.log').read_text().split()==['8','0','3','0','2','0','PASS']
            plan=old.opening[:turn-1]+[old.square(i)+old.square(t)]+old.opening[turn-1:5]
            first=Counter();second=Counter();wait=Counter();last=Counter()
            # Exact reference after the last preparation move.
            ref=simple(0,t,i,k)
            upper=tuple(ref.pieces_mask(pt,chess.BLACK) for pt in chess.PIECE_TYPES)
            moves=[chess.Move.from_uci(u) for u in plan]
            def follow(b,j,who):
                for m in list(b.generate_legal_moves()):
                    if m.to_square>=32:
                        second[j,who,m.to_square^56,b.piece_type_at(m.from_square)-1]+=1
                    else:
                        wait[j]+=1
                        b.push(m);assert b.is_legal(moves[j-1]);b.push(moves[j-1])
                        if j==6:
                            assert not (b.occupied_co[chess.WHITE]&old.UP)
                            assert tuple(b.pieces_mask(pt,chess.BLACK) for pt in chess.PIECE_TYPES)==upper
                            last[who]+=1
                        else:follow(b,j+1,who)
                        b.pop();b.pop()
            def callback(b,who):
                if who!=k:return
                first[who]+=1
                assert b.is_legal(moves[turn-1]);b.push(moves[turn-1]);follow(b,turn+1,who);b.pop()
            old.walk_first(chess.Board(),turn,t,callback)
            assert sum(first.values())==n
            assert data[1:7-turn]==[list(map(str,['stage',j,sum(v for q,v in second.items() if q[0]==j),wait[j]])) for j in range(turn+1,7)]
            got={};got_last={};local=exact=0
            for x in data:
                if x[0]=='group':
                    key=tuple(map(int,x[1:5]));assert key not in got and x[-1] in ('LOCAL','EXACT')
                    got[key]=int(x[5])
                    if x[-1]=='LOCAL':local+=int(x[5])
                    else:exact+=int(x[5])
                if x[0]=='hold':
                    assert x[-1] in ('REF','PASS')
                    got_last[int(x[1])]=int(x[2])
            assert got==second and got_last==last
            assert data[-1]==list(map(str,['result',n,local,exact,'PASS']))
            total[turn]+=n
            print('early',turn,old.square(t),'kind',k,'prefixes',n,'immediate-second histories',local+exact,'waits',sum(wait.values()),'PASS')
    print('new early first-capture histories by turn',sorted(total.items()))
    print('new fifth first-capture total',46828+total[5],'of 82986')
    print('new early first-capture total',47349+sum(total.values()),'of 85020')

def early_c6():
    for k in (B,R):
        a=rows('earlyc6-'+str(k)+'.log')
        if a[-1][-1]!='PASS':continue
        first=Counter();second=Counter();waits=0
        ref=old.setup(0)
        ref.remove_piece_at(chess.B7);ref.remove_piece_at(chess.C6)
        put(ref,18,P,chess.BLACK)
        upper=tuple(ref.piece_at(s) for s in range(32,64))
        def callback(b,who):
            nonlocal waits
            if who!=k:return
            first[who]+=1
            b.push_uci('b7c6')
            for m in list(b.generate_legal_moves()):
                if m.to_square>=32:
                    second[6,who,m.to_square^56,b.piece_type_at(m.from_square)-1]+=1
                else:
                    waits+=1
                    b.push(m);b.push_uci('d8d7')
                    # The exact upper board is the old late c6 proof.
                    assert tuple(b.piece_at(s) for s in range(32,64))==upper
                    b.pop();b.pop()
            b.pop()
        old.walk_first(chess.Board(),5,18,callback)
        n=sum(first.values())
        assert a[0]==list(map(str,['first',5,18,9,k,n]))
        assert a[1]==list(map(str,['stage',6,sum(second.values()),waits]))
        assert a[2]==list(map(str,['hold',k,waits,'REF']))
        got={}
        for x in a:
            if x[0]=='group':
                key=tuple(map(int,x[1:5]));assert key not in got and x[-1] in ('LOCAL','EXACT')
                got[key]=int(x[5])
        assert got==second
        assert a[-1]==list(map(str,['result',n,sum(second.values()),0,'PASS']))
        print('fifth first c6',k,'prefixes',n,'immediate second landings',sum(second.values()),'waits',waits,'PASS')

def pinned_example():
    b=chess.Board()
    for u in 'c2c3 b8c6 d1a4 d7d6 d2d3 c8e6 c1e3 g8f6 e3a7'.split():
        b.push_uci(u)
    assert not b.is_legal(chess.Move.from_uci('c6a7'))
    assert b.is_legal(chess.Move.from_uci('a8a7'))
    print('early a7 pin: Nxa7 illegal, Rxa7 legal PASS')

if __name__=='__main__':
    pinned_example()
    check_third()
    bridge()
    files=['sw-18-9-0-1-18-2.log','sw-18-9-1-1-1-3.log','sw-8-18-0-3-10-3.log','swT-8-18-1-2-11-2.log','swT-8-18-1-3-11-2.log']
    files+=sorted(x.name for pattern in ('swT-8-18-0-*.log','a7q-*.log','a7r0q-*.log','a7b0q-*.log') for x in logs.glob(pattern) if x.stat().st_size)
    covered=check_second(files)
    # Complete the missing typed second events for the two a7 classes.
    # Prior lay8 table confirms every other event in both phases.
    for k in (B,R):
        for p,u,x in ((0,10,R),(0,11,B),(1,11,B)):
            assert covered.get((8,18,p,k,u,x,Q),set())==set(range(32,64)),(k,p,u,x)
    for p,k,lo,hi in [(0,2,10,12),(0,3,10,12),(1,2,11,12),(1,3,11,12)]:
        path=root/'logs'/f'detail-8-18-3-{p}-{k}-{lo}-{hi}-5.log'
        a=[x.split() for x in path.read_text().splitlines()]
        expected={(11,B)} if p else {(10,R),(11,B)}
        assert {(int(x[2]),int(x[3])) for x in a if x[0]=='detail' and x[-1]=='OPEN'}==expected
    print('late plan a8-c8: both first Bxa7 and Rxa7 classes now closed PASS')
    check_e6_complete()
    assert covered.get((18,9,0,1,18,2,Q),set())==set(range(32,64))
    assert covered.get((18,9,1,1,1,3,Q),set())==set(range(32,64))
    check_c6_complete()
    print('late a8-c8 common first-capture frontier: 24 of 26 (previous 20)')
    early_extensions()
