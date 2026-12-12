from itertools import combinations
from pathlib import Path
import json,sys,time
def indices(mask):
    while mask:
        bit=mask&-mask
        yield bit.bit_length()-1
        mask-=bit
def colors(g):
    c=[bin(a).count('1') for a in g]
    while True:
        t=[(c[i],tuple(sorted(c[j] for j in indices(a)))) for i,a in enumerate(g)]
        rank={v:i for i,v in enumerate(sorted(set(t)))}
        d=[rank[v] for v in t]
        if len(set(d))==len(set(c)):return (tuple(sorted(t)),d)
        c=d
def mapping(g,h,c,d):
    n=len(g);assigned=[-1]*n
    pools=[sum(1<<j for j in range(n) if d[j]==v) for v in c]
    def search(free,rest,p):
        if not rest:return assigned.copy()
        i=min(indices(rest),key=lambda j:bin(p[j]&free).count('1'))
        for j in indices(p[i]&free):
            q=p.copy()
            for k in indices(rest^(1<<i)):
                q[k]&=h[j] if g[i]>>k&1 else ~h[j]
            assigned[i]=j
            ans=search(free^(1<<j),rest^(1<<i),q)
            if ans is not None:return ans
        return None
    return search((1<<n)-1,(1<<n)-1,pools)
def make(t,stop):
    levels=[[[]]]; data=[]
    for n in range(stop):
        start=time.monotonic();targets=[]; lookup={}; cls=[]; valid=0
        for g in levels[-1]:
            edge=[(1<<i)|(1<<j) for j,a in enumerate(g) for i in indices(a) if i<j]
            stable=[]
            for vs in combinations(range(n),t-1):
                m=sum(1<<i for i in vs)
                if all(not(g[i]&m) for i in vs):stable.append(m)
            accepted=[]
            for m in range(1<<n):
                if any(m&e==e for e in edge) or any(not(m&s) for s in stable):continue
                h=[v|((m>>i&1)<<n) for i,v in enumerate(g)]+[m]
                key,c=colors(h)
                for pos,d in lookup.get(key,[]):
                    # map new labelled vertices to the representative
                    perm=mapping(h,targets[pos],c,d)
                    if perm is not None:break
                else:
                    pos=len(targets);targets.append(h);lookup.setdefault(key,[]).append((pos,c));perm=list(range(n+1))
                assert len(set(perm))==n+1 and all((h[i]>>j&1)==(targets[pos][perm[i]]>>perm[j]&1) for i in range(n+1) for j in range(n+1))
                accepted.append([m,pos,perm]);valid+=1
            cls.append([edge,stable,accepted])
        levels.append(targets);data.append(cls)
        (Path(__file__).resolve().parent / f'census{t}.json').write_text(json.dumps([levels,data],separators=(',',':')))
        print(t,n+1,len(targets),valid,round(time.monotonic()-start,1),flush=True)
if __name__=='__main__':make(int(sys.argv[1]),int(sys.argv[2]))
