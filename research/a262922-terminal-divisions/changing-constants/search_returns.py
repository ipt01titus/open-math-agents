"""Finite affine reset-word search for fixed offset, reset constant and addition budget."""
from math import gcd,isqrt
from fractions import Fraction
import argparse,json,time
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"four-additions"))
from check_masks import factors,root_balls,check_partition,valuation


def merge(r,M,s,N):
    g=gcd(M,N)
    if (s-r)%g:return None
    n=N//g
    a=0 if n==1 else (s-r)//g*pow(M//g,-1,n)%n
    return (r+M*a)%(M*n),M*n


def linear(r,M,v,w,N):
    h=gcd(v,N)
    if w%h:return None
    n=N//h
    s=0 if n==1 else -w//h*pow(v//h,-1,n)%n
    return merge(r,M,s,n)


def refine(r,M,u,v,w,A,g):
    x=merge(r,M,-u%g,g)
    if x is None:return None
    x=linear(*x,v,w,A*g)
    if x is None:return None
    r,M=x
    assert (v*r+w)%(A*g)==0 and (v*M)%(A*g)==0
    b=(v*r+w)//A;stride=v*M//A
    if gcd(gcd(abs(b),abs(r+u)),gcd(abs(stride),M))!=g:return None
    return r,M


def divisors(n):
    out=[]
    for i in range(1,isqrt(n)+1):
        if n%i==0:
            if i>=2:out.append(i)
            if n//i!=i and n//i>=2:out.append(n//i)
    return sorted(out)


def gap_cap(R,C,K):
    r=K-1
    if r==0:return 0
    M=0
    while 2**M<=C+r*(C+R+r*(M+1)):M+=1
    return max(R+C-1,M-1)


def exact_word(edges):
    pp=set()
    for u,v,w,A,g in edges:pp|=factors(w-v*u)|factors(A*g)
    selected=[]
    for p in sorted(pp):
        H=max(valuation(A*g,p,10000)+1 for u,v,w,A,g in edges)
        forms=[]
        for u,v,w,A,g in edges:forms.extend([(v,w),(1,u)])
        balls=list(root_balls(p,H,forms));check_partition(p,H,forms,balls)
        witness=None
        for r,M,vals in balls:
            if all(vals[2*i]>=valuation(A,p,H) and min(vals[2*i]-valuation(A,p,H),vals[2*i+1])==valuation(g,p,H) for i,(u,v,w,A,g) in enumerate(edges)):
                witness=(p,r,M);break
        if witness is None:return None
        selected.append(witness)
    return selected


def search(R,C,K,initial=(0,1)):
    M=gap_cap(R,C,K);terminal=R+C-1
    max_steps=K+(K-1)*M+terminal+C.bit_length()-1
    out=[];stats=dict(nodes=0,aligned=0)
    def walk(u,v,w,A,adds,run,r,mod,edges):
        stats['nodes']+=1
        if u>max_steps or v>6*A:return
        if adds==K:
            if w%v:return
            distance=w//v-u
            if distance<0 or distance>terminal or distance>=v//gcd(v,A):return
        det=w-v*u
        if det==0:
            stats['aligned']+=1
            choices=exact_word(edges)
            if choices is not None:
                s=Fraction(v,A)
                out.append(dict(R=R,C=C,adds=adds,length=u+1,next=s.numerator,denominator=s.denominator,edges=edges,choices=choices))
            return
        if adds<K and run<=M:
            x=refine(r,mod,u,v,w,A,1)
            if x is not None:walk(u+1,v+A,w+A*(u+R),A,adds+1,0,*x,edges+[(u,v,w,A,1)])
        # If another add follows, this gap is at most M. If this is the final
        # run, it is at most R+C-1. Neither run can exceed the larger bound.
        if run>=max(M,terminal):return
        for g in divisors(abs(det)):
            x=refine(r,mod,u,v,w,A,g)
            if x is None:continue
            B=A*g;h=gcd(gcd(abs(v),abs(w)),B)
            walk(u+1,v//h,w//h,B//h,adds,run+1,*x,edges+[(u,v,w,A,g)])
    walk(0,0,C,1,0,0,*initial,[])
    return out,stats

if __name__=='__main__':
    if not __debug__:raise SystemExit('Run without -O')
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--offset',type=int,default=4);p.add_argument('--constant',type=int,default=7);p.add_argument('--adds',type=int,default=2)
    a=p.parse_args()
    if a.offset<1 or a.constant<1 or a.adds<1:p.error('Positive offset, constant and addition budget are required.')
    rows,stats=search(a.offset,a.constant,a.adds)
    name=Path(__file__).with_name(f'returns-R{a.offset}-C{a.constant}-K{a.adds}.json');name.write_text(json.dumps(dict(R=a.offset,C=a.constant,K=a.adds,gap_cap=gap_cap(a.offset,a.constant,a.adds),stats=stats,rows=rows),indent=2)+'\n')
    print(stats,'survivors',len(rows),'next constants',sorted(set(x['next'] for x in rows)),flush=True)
    for r in rows:print(r['adds'],r['length'],r['next'],[x[-1] for x in r['edges']],flush=True)
