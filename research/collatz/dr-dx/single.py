"""Enumerate using just the DZ gate. Compare the full (start,length) sets."""
import search
def walk(B):
    work=[(1,())]; found=[];visited=0
    while work:
        v,w=work.pop()
        visited+=1
        if not v%3: continue
        a=2 if v%3==1 else 1
        while True:
            x=(v*2**a-1)//3
            if x>1:
                q=(a,)+w
                r=q.count(1)
                L=max(len(t) for t in ''.join('1' if k==1 else '0' for k in q).split('0'))
                n=3**(len(q)+B+r);d=4**(len(q)+B+1)
                ok=n*(x+1)**2<=d*3**L
                if a!=1 and 2*(x-1)*n>=d and not ok:break
                if ok:found.append((x,len(q)))
                work.append((x,q))
            a+=2
    return visited,sorted(found)
if __name__=='__main__':
    for b in range(41):
        visits,hits=walk(b)
        v,_,_,s=search.solve(b)
        assert s==hits
        if b%10==0:print(b,visits,v,len(s),flush=True)
