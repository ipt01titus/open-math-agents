set -eu
sha256sum -c SHA256SUMS
lean DQ.lean
python3 bounds.py
python3 verify.py
python3 - <<'PY'
from bounds import bound
rows=[list(map(int,l.strip('|').replace(' ','').split('|'))) for l in open('Collatz_Muster_3028142.md').read().splitlines() if l.startswith('| ') and l[2].isdigit()]
assert len(rows)==4
for n,r,d,v in rows:
    assert bound(2**72,n,r-1,d)==v<n
print('Table OK')
PY
