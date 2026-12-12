from itertools import combinations
from pathlib import Path
from gen import indices,colors,mapping
import json
w=Path(__file__).resolve().parent
def pc(n):return bin(n).count('1')
def classified(levels, n, t, degrees):
    classes=[];lookup={}; audits=[]
    for d in degrees:
        q=n-d-1; full=(1<<q)-1
        for gi,g in enumerate(levels[q]):
            stable=[[] for _ in range(t)]
            for s in range(1<<q):
                k=pc(s)
                if k<t and all(not(g[i]&s) for i in indices(s)):stable[k].append(s)
            T=[s for k in range(d-1,t-1) for s in stable[k]]
            # The subsets of k marked neighbors can extend by at most t-1-k seed vertices.
            avoided=[0]*(1<<d);counts=[0]*(d+1);hits=[];cover=[0]*q
            def scan(first,used,chosen):
                k=len(chosen);counts[k]+=1
                if k==d:
                    if any(not(d<=pc(g[i])+cover[i]<t) for i in range(q)):return
                    h=[g[i]|sum(1<<(q+j) for j,s in enumerate(chosen) if s>>i&1) for i in range(q)]
                    h += [s|(1<<(n-1)) for s in chosen]+[((1<<d)-1)<<q]
                    key,c=colors(h)
                    for cid,col in lookup.get(key,[]):
                        p=mapping(h,classes[cid],c,col)
                        if p is not None:break
                    else:
                        cid=len(classes); classes.append(h);lookup.setdefault(key,[]).append((cid,c));p=list(range(n))
                    hits.append([chosen,cid,p]);return
                for j in range(first,len(T)):
                    s=T[j]
                    if any(pc(g[x])+cover[x]>=t-1 for x in indices(s)):continue
                    also=[];ok=True
                    for sz,u in used:
                        v=u|s
                        if sz and any(not(v&a) for a in stable[t-sz-1]):ok=False;break
                        also.append((sz+1,v))
                    if not ok:continue
                    for x in indices(s):cover[x]+=1
                    scan(j,used+also,chosen+[s])
                    for x in indices(s):cover[x]-=1
            scan(0,[(0,0)],[])
            audits.append([d,gi,len(T),counts,hits])
            print(d,gi,len(T),counts,len(hits),flush=True)
    return classes,audits
if __name__=='__main__':
    levels,_=json.loads((w/'census5.json').read_text())
    c,a=classified(levels,17,6,[3,4])
    print('classes',len(c),'feasible',sum(len(r[-1]) for r in a))
    (w/'glue17.json').write_text(json.dumps([c,a],separators=(',',':')))
