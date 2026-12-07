"""Checks by enumeration of raw words and small truth tables. Python 3.9+."""
from itertools import combinations, product
from random import Random

from scan_conditional_marginals import (
    mask_pair, close_to_half, middle_template, extreme_intersection, extreme_equations, nonlinear_one_below,
)
from scan_marginal_deficit import marginal
from scan_permutation_text import runs
from scan_quadratic_joint import parity
from scan_unique_isolation import compile_isolated


def pins(m, upto):
    for depth in range(upto+1):
        for ix in combinations(range(m),depth):
            mask = sum(1 << i for i in ix)
            for values in product((0,1), repeat=depth):
                yield mask, sum(b << i for i,b in zip(ix,values)), m-depth


def checks_cnf():
    all_tests = conditional_tests = 0
    samples = [[(1,),(-1,)], [(1,2)], [(1,-2),(2,)], [()], []]
    for formula in samples:
        (a,b), _ = compile_isolated(2,formula,[])
        sat = sum(all(any(bool(x & (1 << (abs(l)-1))) == (l>0) for l in c) for c in formula) for x in range(4))
        h = len(a)
        for L,g in ((1,0),(2,0),(3,0),(1,1),(2,2)):
            x,y = close_to_half(a,b,L,g) if g else mask_pair(a,b,L)
            m=len(x)
            assert m==h+(g+2)*L
            for mask,values,free in pins(m,L-1):
                den=1 << (g+2) if g else 4
                na,nb=((1 << (g+1))+1,(1 << (g+1))-3) if g else (1,1)
                assert marginal(x,mask,values)*den == na*(1 << free)
                assert marginal(y,mask,values)*den == nb*(1 << free)
                conditional_tests+=2
            joint=0
            for word in range(1 << m):
                core=word & ((1 << h)-1)
                flags=[parity(word >> (h+i*L) & ((1 << L)-1)) for i in range(g+2)]
                u,v=flags[:2]
                p,q = runs(a,core) == (not u) and not v, runs(b,core) == (not v) and not u
                for j,flag in enumerate(flags[2:]):
                    if flag:
                        p,q=j==g-1,j!=g-1
                assert (runs(x,word),runs(y,word)) == (p,q)
                joint+=int(p and q)
                all_tests+=1
            assert joint == sat * (1 << ((g+2)*(L-1)))
    return all_tests,conditional_tests


def exhaustive_extremes(m):
    # Rows indexed by the first ell bits. Suffixes encoded in natural read order
    # with the centre most significant, so splitting a row in half fixes that bit.
    ell=m//2
    nrow=1 << ell
    ncol=2*nrow
    weight=ncol//4
    row_pool=[sum(1 << j for j in ix) for ix in combinations(range(ncol),weight)]
    universe=(1 << m)-1
    def word_at(prefix,tail):
        return (prefix << (ell+1)) | tail
    targets=[]
    for a,b in product((0,1), repeat=2):
        targets.append(sum(1 << w for w in range(1 << m)
                           if runs(middle_template(list(reversed(range(m))),a,b),w)))
    tests=[]
    for mask,values,free in pins(m,ell):
        match=sum(1 << w for w in range(universe+1) if w & mask == values)
        tests.append((match,(1 << free)//4))
    lo_mask=(1 << nrow)-1
    patterns={r:(1 << (r & lo_mask)) | (1 << (r >> nrow)) for r in row_pool}
    classified=set()
    considered=0
    for rows in product(row_pool, repeat=nrow):
        considered+=1
        if len(set(rows))>3:
            continue
        distinct=0
        for row in rows:
            distinct |= patterns[row]
        if bin(distinct).count("1")>3:
            continue
        table=sum(row << word_at(i,0) for i,row in enumerate(rows))
        if all(bin(table & mask).count("1")==count for mask,count in tests):
            classified.add(table)
    assert classified==set(targets) and len(classified)==4
    return considered


def mixed_orders():
    rng=Random(1762628)
    total=0
    for m in (3,5,7,9):
        for _ in range(48):
            left,right=list(range(m)),list(range(m))
            rng.shuffle(left)
            rng.shuffle(right)
            a=middle_template(left,rng.randrange(2),rng.randrange(2))
            b=middle_template(right,rng.randrange(2),rng.randrange(2))
            count,w=extreme_intersection(a,b)
            common=[n for n in range(1 << m) if runs(a,n) and runs(b,n)]
            assert count==len(common) and ((w is None and not common) or w in common)
            assert all(4*marginal(a,mask,value)==1 << free for mask,value,free in pins(m,1))
            total+=1
    # A quarter-density scan with two fixed bits fails recognition on length five.
    constrained=[(i,((0,1,1),(1,1,1)) if i<2 else ((0,1,2),(0,1,2))) for i in range(5)]
    assert marginal(constrained)==8 and extreme_equations(constrained) is None
    return total


def identical_transcripts():
    a = [(0, ((0,1,1),(1,1,1)))]
    opposite = [(0, ((1,1,1),(0,1,1)))]
    count = 0
    for L,g in ((4,0),(4,4)):
        def wrapped(b):
            return close_to_half(a,b,L,g) if g else mask_pair(a,b,L)
        yes,no = wrapped(a),wrapped(opposite)
        m=len(yes[0])
        # Every legal (<=L-1 pin) transcript is independent of the unknown answer.
        for mask,value,free in pins(m,L-1):
            den = 1 << (g+2) if g else 4
            nums = ((1 << (g+1))+1,(1 << (g+1))-3) if g else (1,1)
            for scan,numer in zip(yes+no,nums+nums):
                assert den*marginal(scan,mask,value)==numer*(1 << free)
            count+=1
        assert runs(yes[0],0) and runs(yes[1],0)
        for x in range(2):
            for u,v in product((0,1),repeat=2):
                raw=x | (u << 1) | (v << (1+L))
                assert not (runs(no[0],raw) and runs(no[1],raw))
    return count


def nonlinear_checks():
    tested=0
    for ell in (2,3,4,5):
        scan=nonlinear_one_below(ell)
        L=ell-1
        for mask,val,free in pins(len(scan),L):
            assert marginal(scan,mask,val)*4 == 1 << free
            tested+=1
        # All of U is zero, while the next input z1 is one.
        assert marginal(scan,(1 << (L+1))-1,1 << L)==0
        assert extreme_equations(scan) is None
        x=(1 << 0) | (1 << L) | (1 << (L+3))
        y=(1 << (L+1)) | (1 << (L+3))
        assert all(runs(scan,w) for w in (0,x,y)) and not runs(scan,x^y)
    return tested


if __name__=="__main__":
    words,counts=checks_cnf()
    print(f"{words} raw-word comparisons; {counts} pinned marginal comparisons; 25 CNF transformations.")
    for m in (3,5):
        print(f"m={m}: {exhaustive_extremes(m)} row tables covered; exactly four extremal functions in the fixed order.")
    print(f"{mixed_orders()} two-scan count and witness comparisons in mixed variable orders.")
    print(f"{identical_transcripts()} matching conditional profiles on explicit YES/NO pairs (ordinary and near-half densities).")
    print(f"{nonlinear_checks()} pin checks of non-affine examples exactly one order below the odd maximum.")
