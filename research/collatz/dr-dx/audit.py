from itertools import product,groupby
def stats(w):
    return w.count(1),max((len(list(g)) for k,g in groupby(w) if k==1),default=0)
def score(y,w,B):
    r,l=stats(w)
    return 3**(len(w)+B+r-l)*(y+1)**2<=4**(len(w)+B+1)
def path(y):
    w=[];xs=[y]
    while y!=1:
        v=3*y+1;a=(v&-v).bit_length()-1
        w.append(a);y=v>>a;xs.append(y)
    return w,xs
count=0
for n in range(13):
    for w in product((1,2),repeat=n):
        for i in range(n):
            if w[i]!=1:
                assert stats(w)[1]==max(stats(w[:i])[1],stats(w[i:])[1])
                count+=1
print('boundary cases',count)
checked=0
for y in range(3,10000,2):
    w,xs=path(y)
    B=0
    while not score(y,w,B):B+=1
    for i,x in enumerate(xs[:-1]):
        p,q=w[:i],w[i:]
        if 2*(x-1)*3**(len(q)+B+stats(q)[0])>=4**(len(q)+B+1):
            if q[0]!=1:
                assert score(x,q,B) and stats(p)[1]<stats(q)[1]
                checked+=1
            elif y==7 and i==1:
                assert not score(x,q,B)
                print('crossing',y,x,B,p,q)
print('safe',checked)
