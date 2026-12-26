"""Audit the new development-order strategy for the single W3 Nxc6 history.
The 8 alternate W5 abstraction results and optional additional generic
tests are external search certificates; this checks exact coverage.
"""
from pathlib import Path
import sys,json
from collections import Counter
import prepare_nc6_alt as p
from prepare_nc6_alt import cases,chosen,prefix,here,chess,UP,components,generic_key
from audit_early import a,audit,rows,obkey,abstract,verify as old_verify
from audit_nc6 import supplement
from prepare_nc6 import prepare
prior=here.parent/'ChessBlackSeventeen/logs'
def verify(logs=here/'logs'):
    s0=supplement(prior);new_generic=set(s0[0]);known=s0[1]
    fixtures,groups,mapping=prepare([prior/f'Early{turn}-Nc6.log' for turn in (3,4)])
    byid={i:z for i,z in groups.values()}
    # Extra original-order high-budget certificates if present.
    for f in sorted(logs.glob('Ori[0-9][0-9].log')):
        source=tuple(map(int,rows(f.with_suffix('.txt'))[0]));i=source[0]
        assert source[1:]==byid[i]
        for l in rows(f):
            assert l[0]=='retry' and int(l[1])==i
            z=byid[i];assert tuple(map(int,l[2:7]))==(*z[:3],*z[4:6])
            if l[7]=='PASS':new_generic.add(generic_key(z))
            else:assert l[7]=='OPEN'
    # Independent old audits (including final transposed invariant).
    n3,_=old_verify(prior/'Early3-Nc6.log',supplement=(new_generic,known))
    n4,_=old_verify(prior/'Early4-Nc6.log',supplement=(new_generic,known))
    # Enumerate selected four W4 prefixes with both development orders.
    x,q,w6,lq=cases()
    assert x==json.loads((logs/'Nc6AltCases.json').read_text())
    reps={}
    for r in x:reps.setdefault(generic_key(tuple(r['row'])),r)
    byrep={r['id']:r['row'] for r in reps.values()}
    assert {int(l[0]):list(map(int,l[1:])) for l in rows(logs/'Nc6AltInput.txt')}==byrep
    positive=set()
    for f in sorted(logs.glob('NA[0-9][0-9]*.log')):
        for l in rows(f):
            assert l[0]=='retry';i=int(l[1]);z=byrep[i]
            assert list(map(int,l[2:7]))==[*z[:3],*z[4:6]]
            if l[7]=='PASS':positive.add(generic_key(tuple(z)))
            else:assert l[7]=='OPEN'
    assert len(positive)<=len(reps)
    # Check every legal second landing of the actual adaptive strategy:
    # ...Nf6 after chosen W4 and ...Be6 on a further quiet W5; otherwise
    # retain the previously audited ...Be6, then ...Nf6. Both branches
    # reach exactly the old W6 board on quiet W5.
    groups0={tuple(map(int,l[1:5])):l[6] for l in rows(prior/'Early3-Nc6.log') if l[0]=='group'}
    def proved(b,j,t,k,q):
        z=[j,t,k,q]
        if groups0[tuple(z)]=='PASS':return True
        row=components(b)
        if generic_key((j,t,k,0,4,q,*row)) in new_generic:return True
        fto=known.get(obkey(row,4,q))
        if fto is None:return False
        st,obs=abstract(b,4,q)
        assert b.is_legal(chess.Move(a.sq(fto[0]),a.sq(fto[1])))
        audit.safe_observed(st,obs,*fto)
        return True
    b=chess.Board()
    for m in prefix:b.push_uci(m)
    stats=Counter();unproved=[]
    for m in list(b.legal_moves):
        assert m.to_square<32
        u=m.uci()
        b.push(m)
        use=u in chosen
        first,second=('g8f6','c8e6') if use else ('c8e6','g8f6')
        b.push_uci(first);stats['W4']+=1
        for mv in list(b.legal_moves):
            t,k=mv.to_square^56,b.piece_type_at(mv.from_square)-1
            q0=3-int(b.is_capture(mv))
            b.push(mv)
            if mv.to_square>=32:
                stats['W5 alt' if use else 'W5 old']+=1
                ok=generic_key((5,t,k,0,4,q0,*components(b))) in positive if use else proved(b,5,t,k,q0)
                if not ok:unproved.append([m.uci() for m in b.move_stack])
            else:
                stats['quiet W5']+=1
                b.push_uci(second)
                # Reconstruct former move order from the original prefix.
                v=chess.Board()
                for z in [*prefix,u,'c8e6',mv.uci(),'g8f6']:v.push_uci(z)
                assert components(b)==components(v)
                for mm in list(b.legal_moves):
                    t,k=mm.to_square^56,b.piece_type_at(mm.from_square)-1
                    cap=3-int(b.is_capture(mm));b.push(mm)
                    if mm.to_square>=32:
                        stats['W6']+=1
                        if not proved(b,6,t,k,cap):unproved.append([m.uci() for m in b.move_stack])
                    else:
                        stats['quiet W6']+=1
                        b.push_uci('d8d7');b.pop()
                    b.pop()
                b.pop()
            b.pop()
        b.pop();b.pop()
    print('Alternative W5 classes:',len(positive),'/',len(reps),'from',len(x),'legal moves')
    print('Exact selected-prefix transpositions:',q,'W5 quiet;',w6,'W6 landings;',lq,'W6 exterior')
    print('Adaptive W3 strategy:',dict(stats),'unresolved continuations',len(unproved))
    print('Adaptive W3 root:',int(not unproved),'/ 1')
    nw3=max(n3,int(not unproved))
    print('Total W3+W4 Nxc6 roots:',nw3+n4,'/ 53; improvement over Research XVII:',nw3+n4-41)
    print('Cumulative early capture histories:',84764+nw3+n4-41,'/ 85020')
    return nw3+n4-41
if __name__=='__main__':verify()
