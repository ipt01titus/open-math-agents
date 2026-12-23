set -eu
sha256sum -c SHA256SUMS
lean Local.lean
python3 verify.py
python3 - <<'PY'
from deadline import budget
data=open('Collatz_Wechsel_3026402.md').read().splitlines()
rows=[list(map(int,l.strip('|').replace(' ','').split('|'))) for l in data if l.startswith('| ') and l[2].isdigit()]
assert len(rows)==6
for count,f,h in rows:
    assert budget(72,count)==(f,h)
    print(count,f,h)
from gapcalc import F,a,f
assert (f+F(1,3*2**71))/a<F(1585,1000)
PY
