"""Cross-check early first strikes on the concrete board using python-chess."""
import chess
from collections import Counter
from pathlib import Path
prefix=['b8c6','d7d6']
be='c8e6'
nf='g8f6'
qe='e7e6'
short={
'a7':['a8a7',be,nf],
'h7':['h8h7',be,nf],
'b7':['c8b7',nf,qe],
'c6':['b7c6',be,nf],
'c8':['a8c8',nf,qe],
'g7':['f8g7',be,nf],
'f7':['e8f7','f7e8',nf,be,'d8d7'],
'd6':['d8d6',be,nf],
}
counts=Counter()
stages=Counter()
firsts={}
def walk(b,j=1,label=None):
    for m in list(b.generate_legal_moves()):
        high=m.to_square>=32
        if j<3:
            if high:continue
            move=prefix[j-1]
        elif j==3:
            if not high:continue
            s=chess.square_name(m.to_square)
            label=chess.piece_symbol(b.piece_type_at(m.from_square)).upper()+s
            if b.is_capture(m):
                counts[label]+=1
                firsts[' '.join(x.uci() for x in b.move_stack+[m])]=label
            else:continue
            move=short[s][0]
        elif high:
            stages[label,'second']+=1
            if label=='Bf7' and j<6 and m.to_square==chess.H5 and b.piece_type_at(m.from_square)==chess.QUEEN:
                stages[label,j]+=1
            continue
        else:
            move=short[label[1:]][j-3]
        b.push(m)
        b.push_uci(move)
        if j<length.get(label,5):walk(b,j+1,label)
        else:stages[label,'waits']+=1
        b.pop()
        b.pop()
if __name__=="__main__":
    root=Path(__file__).resolve().parents[1]/'logs'
    checked={}
    length={}
    for line in (root/'strike.log').read_text().splitlines():
        name,n,second,waits,result=line.split()
        assert name not in checked and result=="PASS"
        checked[name]=int(n),int(second),int(waits)
    waits_ok=set()
    for line in (root/'fhold.log').read_text().splitlines():
        name,rest=line.split(' ',1)
        assert rest=='...Kxf7 ...Ke8 ...Nf6 ...Be6 5/2 PASS'
        waits_ok.add(name)
    split={}
    for line in (root/'fseven.log').read_text().splitlines():
        p,q,name,d,n,waits,steps,result=line.split()
        assert name not in checked and result=="PASS" and name in ('Bf7','Qf7')
        assert name in waits_ok and int(d)==6
        split[name]=int(p),int(q)
        trace=(root/(name+"-prefix.log")).read_text().splitlines()
        assert trace[-1]=="check 5 21 1 "+("7052" if name=="Qf7" else "3475")
        local=set()
        for row in trace[:-1]:
            test,j,t,piece,count=row.split()
            key=int(j),int(t),int(piece)
            if test=='check':local.add(key)
            else:
                assert test=='concrete'
                local.discard(key)
        assert len(local)==(61 if name=="Qf7" else 73)
        length[name]=int(d)
        checked[name]=int(n),None,int(waits)
    walk(chess.Board())
    for name,(p,q) in split.items():
        assert stages[name,'second']==p+q+(41 if name=='Bf7' else 0) and min(p,q)>0
    if 'Bf7' in length:
        name,d,n,waits,steps,result=(root/'qh5.log').read_text().split()
        assert name=='Bf7' and int(d)==6 and result=='PASS'
        assert checked[name]==(int(n),None,int(waits))
        assert stages[name,4]==2 and stages[name,5]==39
        print("Bf7 second landing Qh5",2,39,"PASS")
    assert sum(counts.values())==len(firsts)==32
    assert checked.keys()==counts.keys() and set(length)=={"Bf7","Qf7"}
    total=0
    for name in sorted(counts):
        n,second,waits=checked[name]
        assert counts[name]==n and waits==stages[name,'waits']
        assert second is None or second==stages[name,'second']
        total+=n
        print(name,n,stages[name,'second'],waits,"PASS")
    assert total==32
    print("Covered",total,"of",sum(counts.values()),"first captures on White turn three")
