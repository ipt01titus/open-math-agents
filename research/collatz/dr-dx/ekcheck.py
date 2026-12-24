"""Reproduce section 6.23. Run without -O. Multiple full sweeps can take several minutes."""
from ekcount import dp, intervals,caps
from ekaudit import cross,brute,mix
assert __debug__
assert all(caps[d][x]==mix[d][(x+1)%729] for d in range(6) for x in range(729))
brute()
_,h,w,u=list(dp(1,384,legacy=True))[-1]
assert intervals(h,w,u)[2:]==(506634192328,506634219913)
print('EJ baseline OK',flush=True)
for k,up,extra in [(1,False,False),(2,False,False),(3,False,False),(5,False,False),(5,True,False),(5,False,True),(5,True,True)]:
    one=list(dp(k,384,up,with_mix=extra))[1:]
    two=list(cross(k,384,up,with_mix=extra))
    assert one==two
    i,h,w,u=one[-1]
    assert i==384 and h+w+u==2**380
    print(k,'upper',up,'mixed',extra,'scaled by 10^12',*intervals(h,w,u),flush=True)
    print('hits, wins, open',h,w,u,flush=True)
