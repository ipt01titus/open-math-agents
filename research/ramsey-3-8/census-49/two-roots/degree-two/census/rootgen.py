from gen import colors, mapping, indices
from pathlib import Path
from itertools import combinations
import json,time,sys
w=Path(__file__).resolve().parent
def gen(d):
    q=16-d;levels0,_=json.loads((w/'census5.json').read_text())
    levels=[[[0]+[r<<1 for r in g] for g in levels0[q]]]; audits=[]
    for added in range(d):
        t0=time.monotonic();n=q+1+added;hs=[]; lookup={};checks=[];valid=0
        for g in levels[-1]:
            E=[(1<<i)|(1<<j) for j,a in enumerate(g) for i in indices(a) if i<j]
            S=[]
            for vs in combinations(range(n),5):
                m=sum(1<<i for i in vs)
                if all(not(g[i]&m) for i in vs):S.append(m)
            accepted=[]
            for tr in range(1<<q):
                s=1|(tr<<1)
                if any(s&e==e for e in E) or any(not(s&x) for x in S):continue
                h=[v|((s>>i&1)<<n) for i,v in enumerate(g)]+[s]
                # Append a root tag to the refinement colors before searching for an isomorphism.
                key,cc=colors(h); c=[2*v+(i==0) for i,v in enumerate(cc)]
                key=(key,c[0])
                for k,cs in lookup.get(key,[]):
                    p=mapping(h,hs[k],c,cs)
                    if p is not None:break
                else:
                    k=len(hs);hs.append(h);lookup.setdefault(key,[]).append((k,c));p=list(range(n+1))
                assert p[0]==0
                accepted.append([s,k,p]);valid+=1
            checks.append([E,S,accepted])
        levels.append(hs);audits.append(checks)
        print(d,q,n+1,len(hs),valid,round(time.monotonic()-t0,2),flush=True)
        (w/f'root{d}.json').write_text(json.dumps([levels,audits],separators=(',',':')))
if __name__=='__main__':gen(int(sys.argv[1]))
