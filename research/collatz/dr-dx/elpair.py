from elcount import dp,intervals
from elcheck import audit
K,N=7,192
for up in (False,True):
    v=list(dp(K,N,up))[1:]
    u=list(audit(K,N,up))
    assert u==v
    for i,h,w,z in v:print(i,int(up),*intervals(h,w,z),h,w,z)
