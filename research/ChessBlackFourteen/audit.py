"""Independent python-chess audit of the b7 adaptive frontier and early
prefix counts. The local recursive search is NOT independently re-proved.
All log coordinates are a8=0, b8=1, ..., h1=63.
"""
from pathlib import Path
from collections import Counter
import sys
import chess
import chess.pgn
root=Path(__file__).resolve().parent
logs=root/'logs'
sys.path.insert(0,str(root.parent/'ChessBlackTwelve'))
import audit as old
assert Path(old.__file__).resolve().parent==root.parent/'ChessBlackTwelve'

P,N,B,R,Q,K=range(6)
sq=lambda i:i^56
name=lambda i:chess.square_name(sq(i))
color=lambda i:((i>>3)^i)&1
stock0=Counter({(N,0):2,(R,0):2,(B,0):1,(B,1):1,(Q,0):1})
def cls(k,i):return (k,color(i) if k==B else 0)
def put(b,i,k,c=chess.WHITE):b.set_piece_at(sq(i),chess.Piece(k+1,c))
def unit(k):return k not in (P,K)
def rows(n):return [line.split() for line in (logs/n).read_text().splitlines() if line.strip()]

class State:
    def __init__(self,b,w=(),stock=None,d=5,q=3):
        self.b=b.copy(stack=False);self.w=list(w);self.stock=stock0.copy() if stock is None else stock.copy()
        self.d=d;self.q=q
    def copy(self):return State(self.b,self.w,self.stock,self.d,self.q)
    def take(self,j,depart=False):
        i,k=self.w[j];self.b.remove_piece_at(sq(i))
        if depart and unit(k):self.stock[cls(k,i)]+=1
        self.w[j]=self.w[-1];self.w.pop()
    def add(self,i,k,external=True):
        self.w.append((i,k));put(self.b,i,k)
        if external and unit(k):
            self.stock[cls(k,i)]-=1;assert self.stock[cls(k,i)]>=0
    def after_black(self,f,t):
        s=self.copy()
        b=s.b;b.turn=chess.BLACK
        assert b.piece_at(sq(f)) and b.color_at(sq(f))==chess.BLACK
        m=chess.Move(sq(f),sq(t))
        assert b.is_pseudo_legal(m),(b.fen(),m.uci())
        assert not (chess.between(sq(f),sq(t)) & old.DOWN)
        for j,(i,k) in enumerate(s.w):
            if i==t:
                assert k!=K
                s.w[j]=s.w[-1];s.w.pop();break
        b.push(m);b.clear_stack()
        king=b.king(chess.BLACK)
        assert not b.is_attacked_by(chess.WHITE,king),(b.fen(),m.uci())
        count=0
        # The omitted lower pieces can only BLOCK one another's rays;
        # every single allowed white exterior attacker must be harmless.
        for i in range(32,64):
            assert b.piece_at(sq(i)) is None
            for k in range(6):
                if unit(k) and s.stock[cls(k,i)]<=0:continue
                if k==P and i>=56:continue
                put(b,i,k)
                assert not b.is_attacked_by(chess.WHITE,king),(b.fen(),m.uci(),name(i),k)
                b.remove_piece_at(sq(i));count+=1
        global safety_checks
        safety_checks+=count
        b.turn=chess.WHITE
        return s
    def events(self):
        b=self.b;b.turn=chess.WHITE
        ans={(0,-1,-1,-1):(self.d,self.q)}
        def add(op,j,m,k):
            i=m.to_square^56
            if i>=32:
                if op==1:ans[3,j,m.from_square^56,k]=(self.d,self.q)
                return
            if b.piece_type_at(m.to_square)==chess.KING:return
            if m.promotion:raise AssertionError(('unexpected promotion',b.fen(),m.uci()))
            cap=int(b.color_at(m.to_square)==chess.BLACK)
            if cap>self.q:return
            # A king may not enter a square guarded by any black core
            # occupant. Check with source and captured piece removed.
            if k==K:
                after=b.copy(stack=False);after.push(m)
                if after.is_attacked_by(chess.BLACK,m.to_square):return
            ans[op,j,i,k]=(self.d-1,self.q-cap)
        for j,(i,k) in enumerate(self.w):
            for m in list(b.generate_pseudo_legal_moves(from_mask=1<<sq(i))):
                add(1,j,m,k)
        # Exact possible source squares for each inbound man, ignoring
        # the unspecified exterior blockers and pin restrictions.
        for i in range(32,64):
            for k in range(6):
                if unit(k) and self.stock[cls(k,i)]<=0:continue
                if k==P and i>=56:continue
                put(b,i,k)
                for m in list(b.generate_pseudo_legal_moves(from_mask=1<<sq(i),to_mask=old.UP)):
                    add(2,-1,m,k)
                b.remove_piece_at(sq(i))
        return ans
    def after_white(self,op,j,t,k):
        assert (op,j,t,k) in self.events(),(self.b.fen(),op,j,t,k)
        s=self.copy()
        if op==0:return s
        if op==3:s.take(j,depart=True);return s
        cap=int(s.b.color_at(sq(t))==chess.BLACK)
        if op==1:s.take(j)
        s.add(t,k,external=(op==2));s.d-=1;s.q-=cap
        assert s.q>=0
        return s

safety_checks=0
def root_b7(k):
    states=[]
    for p in (0,1):
        a=State(old.setup(p));a.add(9,k)
        states.append(a.after_black(2 if p else 0,1))
    s,t=states
    assert s.b.board_fen()==t.b.board_fen() and s.w==t.w and s.stock==t.stock
    return s
def trail(s,items):
    for x in items:
        s=s.after_black(*x) if len(x)==2 else s.after_white(*x)
    return s
def phase(n,s,missing,wait=True):
    data=rows(n)
    got={}
    for x in data:
        if x[0]!='next':continue
        op,j,t,k,d,q=map(int,x[1:7]);key=op,j,t,k
        assert key not in got and x[7] in ('PASS','OPEN')
        got[key]=(d,q,x[7])
    required=s.events()
    if not wait:required.pop((0,-1,-1,-1))
    assert set(required)<=set(got),(n,set(required)-set(got))
    assert all(got[k][:2]==v for k,v in required.items()),n
    gaps={k for k,v in got.items() if v[2]=='OPEN'}
    assert gaps==set(missing),(n,gaps,set(missing))
    assert data[-1][:3]==['phase',str(len(got)),str(len(gaps))],n
    print(n,'required',len(required),'listed',len(got),'open',len(gaps),'PASS coverage')
def leaf(n):
    a=rows(n)
    assert a[-1][:3]==['cover','1','0'] and any(x==['row','0','32','0','PASS','-1','-1'] for x in a),n
def generic(n):
    a=rows(n)
    assert len(a)==1 and a[0][0]=='generic' and a[0][7]=='PASS',n
def ent(i,k):return (2,-1,i,k)
def inside(j,i,k):return (1,j,i,k)
def wait():return (0,-1,-1,-1)

def b7():
    q=root_b7(Q);r=root_b7(R)
    for k,i,j in [(R,8,5),(Q,9,4)]:
        a=(root.parent/'ChessBlackThirteen/experiments'/f'diag2-{i}.log').read_text().splitlines()
        assert a[-1].split()[3:6]==[str(j),'wait','0']
        st=r if k==R else q
        assert sum(x[0] in (1,2) for x in st.events())==int(a[-1].split()[2])

    # Previous Q diagnostic: smaller wait table was explicitly open.
    for n in ('b7G-4-1-18-4.log','b7G-4-2-18-1.log','b7G-3-2-18-1.log','b7G-3-2-20-4.log'):
        generic(n)
    # Qb7 stays put. Rxb7 is safe, followed by reversible Rb7-b8.
    qb=trail(q,[(1,9)])
    phase('b7P-4-0-9-4--1.log',qb,[ent(9,R),ent(26,N)],False)
    for n in ('qwait-9-3.log','qwait-26-1.log'):leaf(n)
    qa=trail(qb,[(9,1)])
    phase('b7P-4-0-9-4-9.log',qa,[ent(1,R),ent(18,N)],False)
    for n in ('qwait-1-3.log','qwait-18-1.log'):leaf(n)
    assert qa.after_black(1,9).b.board_fen()==qb.b.board_fen()
    print('Q-first unchanged-core branch: closed reversible wait invariant PASS')
    # Rb7 stays put. Rxb7 is safe; shuttle b7--b5 (NOT b8).
    rb=trail(r,[(1,9)])
    phase('b7P-3-0-9-3--1.log',rb,[ent(9,Q),ent(9,R),ent(18,N),ent(26,N)],False)
    for n in ('rwait-0-9-4.log','rwait-0-9-3.log','rwait-0-18-1.log','rwait-0-26-1.log'):leaf(n)
    ra=trail(rb,[(9,25)])
    phase('extraPhase-3-0-9-25-9.log',ra,[ent(26,N)],False)
    leaf('rwaitb5-26-1.log')
    assert ra.after_black(25,9).b.board_fen()==rb.b.board_fen()
    print('R-first unchanged-core branch: closed Rb7-b5 reversible wait invariant PASS')
    # Qxb8: choose Qc8 or Qd8 depending on the exact pair of lower
    # white knight squares. The pair stays unchanged until a knight moves.
    q2=q.after_white(*inside(0,1,Q))
    qc=q2.after_black(11,2);qd=q2.after_black(11,3)
    phase('b7Block-4-2.log',qc,[ent(9,R),ent(18,B)])
    phase('b7Block-4-3.log',qd,[ent(9,R),ent(18,B),wait()])
    leaf('qd8wait.log')
    r7c=trail(qc,[ent(9,R),(4,3)])
    phase('qtrail-9-3-4,3.log',r7c,[ent(18,N)])
    leaf('b7Many-9-3-4,3-2,-1,18,1.log')
    r7d=trail(qd,[ent(9,R),(3,2)])
    phase('qd8Rb7-3,2.log',r7d,[])
    bc=trail(qc,[ent(18,B),(4,3)])
    phase('qtrail-18-2-4,3.log',bc,[ent(24,N),ent(26,N)])
    for i in (24,26):
        st=trail(bc,[ent(i,N),(2,1)])
        phase(f'qSmallTrail-{i}-2,1.log',st,[ent(1,R)])
    bd=trail(qd,[ent(18,B),(21,11)])
    phase('qd8Trail-18-2-21,11.log',bd,[ent(16,N)])
    end=trail(bd,[ent(16,N),(13,21)])
    phase('qd8Na6f6.log',end,[ent(30,N)])
    def jumps(i):return {j for j in range(32,64) if chess.BB_KNIGHT_ATTACKS[sq(i)]&(1<<sq(j))}
    assert jumps(16)=={33}
    assert jumps(30)=={36,45,47}
    assert not (jumps(24)&{33,36,45,47})
    assert jumps(26)&{33,36,45,47}=={36}
    c=0;dd=0
    for a in range(32,64):
        for b in range(a+1,64):
            pair={a,b}
            if 33 in pair and pair&{36,45,47}:
                c+=1
                for i in (24,26):
                    for j in pair&jumps(i):
                        assert i==26 and j==36 and pair-{j}=={33}
                        # Remaining Nb4 blocks every lower rook from b8.
                        t=trail(bc,[ent(26,N),(2,1)])
                        put(t.b,33,N)
                        for u in range(32,64):
                            if u==33:continue
                            put(t.b,u,R)
                            assert not (t.b.attacks_mask(sq(u))&(1<<sq(1)))
                            t.b.remove_piece_at(sq(u))
            else:
                dd+=1
                assert not ((a in jumps(16) and b in jumps(30)) or (b in jumps(16) and a in jumps(30)))
    assert (c,dd)==(3,493)
    print('Qxb8: Qc8 for 3 pairs, Qd8 for 493 distinct knight pairs; all 496 covered PASS')
    # Rb7 case: additional adaptive one-move roots after new Qxc6.
    st=r.after_white(*ent(18,Q))
    good=set();seen=set()
    for n in ('b7W-3-2-18-4-3-32-48-1.log','b7W-3-2-18-4-3-48-64-1.log'):
        for x in rows(n):
            if x[0]!='event':continue
            i=int(x[6]);assert i not in seen;seen.add(i)
            if x[8]!='PASS':continue
            good.add(i)
            # Known remaining rook: a tested root must be safe even
            # with this exact exterior occupant plus arbitrary others.
            f,t=map(int,x[9:11]);assert t<32
            s=st.copy()
            put(s.b,i,R);s.stock[cls(R,i)]-=1
            # Use explicit observed square rather than counting it as
            # part of the unobserved stock.
            b=s.b;b.turn=chess.BLACK;m=chess.Move(sq(f),sq(t))
            assert b.is_pseudo_legal(m) and not(chess.between(sq(f),sq(t))&old.DOWN)
            b.push(m);k=b.king(chess.BLACK)
            assert not b.is_attacked_by(chess.WHITE,k),(i,f,t)
            for u in range(32,64):
                if u==i:continue
                for kk in range(6):
                    if unit(kk) and s.stock[cls(kk,u)]<=0:continue
                    if kk==P and u>=56:continue
                    put(b,u,kk)
                    assert not b.is_attacked_by(chess.WHITE,k),(i,f,t,u,kk)
                    b.remove_piece_at(sq(u))
    assert seen==set(range(32,64)) and seen-good=={33,41,49,57}
    print('R-first Qxc6 branch: 28 of 32 distinct remaining-rook squares checked PASS; b-file still open')
    rt=st.after_black(1,9)
    phase('rQc6afterRb7.log',rt,[ent(9,R)])
    ru=trail(rt,[ent(9,R),(11,18)])
    phase('rQc6Rxb7Qxc6.log',ru,[inside(0,1,R)])
    rv=trail(ru,[inside(0,1,R)])
    # All but two of the original light bishop's 16 lower squares
    # suffice for the final conditional two-response certificate.
    seen=set();good=set()
    for x in rows('rQc6Rxb7Rb8-B2.log'):
        if x[0]!='row':continue
        i=int(x[2]);assert color(i)==0 and i not in seen;seen.add(i)
        if x[4]!='PASS':continue
        good.add(i);f,t=map(int,x[5:7]);assert (f,t)==(20,2)
        b=rv.b.copy();put(b,i,B);st=rv.stock.copy();st[cls(B,i)]-=1
        b.turn=chess.BLACK;m=chess.Move(sq(f),sq(t));assert b.is_pseudo_legal(m)
        b.push(m);k=b.king(chess.BLACK)
        assert not b.is_attacked_by(chess.WHITE,k)
        for u in range(32,64):
            if u==i:continue
            for kk in range(6):
                if unit(kk) and st[cls(kk,u)]<=0:continue
                if kk==P and u>=56:continue
                put(b,u,kk)
                assert not b.is_attacked_by(chess.WHITE,k),(i,u,kk)
                b.remove_piece_at(sq(u))
    assert seen=={j for j in range(32,64) if color(j)==0} and seen-good=={38,47}
    print('R-first Qxc6 Rxb7 Rb8 continuation: 14 of 16 light-bishop fields certified; g4/h3 open')
    print('universal single-exterior-attack safety checks',safety_checks)

def counterexample():
    with (root/'experiments/b7-double-rook-mate.pgn').open() as f:g=chess.pgn.read_game(f)
    b=g.board();landings=[];captures=[];seen=set()
    for i,m in enumerate(g.mainline_moves(),1):
        key=(b.board_fen(),b.turn);assert key not in seen;seen.add(key)
        assert b.is_legal(m) and not b.is_game_over(claim_draw=True)
        if b.turn==chess.WHITE and m.to_square>=32:
            landings.append(i)
            if b.is_capture(m):captures.append(i)
        b.push(m)
    assert b.is_checkmate() and b.turn==chess.BLACK and i==39
    assert landings==captures==[35,37,39]
    print('actual PGN: 39 legal plies, no preceding game end/claim, 3 landings and 3 captures; Black checkmated PASS')

def early():
    total=Counter()
    for path in sorted(logs.glob('early*.log')):
        data=rows(path.name)
        if not data or data[-1][0]!='result' or data[-1][-1]!='PASS':continue
        turn,t,i,k,n=map(int,data[0][1:])
        finish=5 if t==19 and i==3 else 6
        plan=old.opening[:turn-1]+[name(i)+name(t)]+old.opening[turn-1:finish-1]
        moves=[chess.Move.from_uci(u) for u in plan]
        ref=old.setup(0);ref.remove_piece_at(sq(t))
        ref.turn=chess.BLACK;ref.push(chess.Move(sq(11 if t==19 and i==3 else i),sq(t)))
        upper=tuple(ref.pieces_mask(pt,chess.BLACK) for pt in chess.PIECE_TYPES)
        first=Counter();second=Counter();waits=Counter();last=Counter()
        def follow(b,j,who):
            for m in list(b.generate_legal_moves()):
                if m.to_square>=32:
                    second[j,who,m.to_square^56,b.piece_type_at(m.from_square)-1]+=1
                else:
                    waits[j]+=1
                    b.push(m);assert b.is_legal(moves[j-1]);b.push(moves[j-1])
                    if j==finish:
                        assert not (b.occupied_co[chess.WHITE]&old.UP)
                        assert tuple(b.pieces_mask(pt,chess.BLACK) for pt in chess.PIECE_TYPES)==upper
                        last[who]+=1
                    else:follow(b,j+1,who)
                    b.pop();b.pop()
        def callback(b,who):
            if who!=k:return
            first[who]+=1;assert b.is_legal(moves[turn-1]);b.push(moves[turn-1]);follow(b,turn+1,who);b.pop()
        old.walk_first(chess.Board(),turn,t,callback)
        assert sum(first.values())==n
        assert data[1:finish-turn+1]==[list(map(str,['stage',j,sum(v for q,v in second.items() if q[0]==j),waits[j]])) for j in range(turn+1,finish+1)]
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
        print('early',turn,name(t),'kind',k,'prefixes',n,'immediate-second histories',local+exact,'waits',sum(waits.values()),'PASS')
    print('new early first-capture histories by turn',sorted(total.items()))
    print('new early total',79405+sum(total.values()),'of 85020')
    print('fifth total unchanged',78707,'of 82986')

if __name__=='__main__':
    counterexample();b7();early()
