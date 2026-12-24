from pathlib import Path
import re,sys,chess,collections
first=set(m.uci() for m in chess.Board().legal_moves)
res=collections.Counter()
for l in Path(sys.argv[1]).read_text().splitlines():
    if l=='strictMate=1 TT=1':continue
    u,depth,defender,status,*rest=l.split()
    assert depth=='10' and defender=='black' and status=='1',l
    first.remove(u)
    for k,v in (s.split('=') for s in rest):
        if k!='cpu':
            res[k]+=int(v)
print(dict(res))
print('missing:',sorted(first))
assert not first
