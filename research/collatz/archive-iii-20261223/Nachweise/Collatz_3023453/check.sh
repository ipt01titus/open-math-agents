set -eu
sha256sum -c SHA256SUMS
lean Density.lean
lean Bound.lean
python3 check.py
python3 - <<'PY'
from exact import short,leave,words
from density import make,constants
constants()
assert max(leave(n) for n in range(2,1024))==12
assert [tuple(map(int,l.split())) for l in open("small.txt")]==list(short())
assert [tuple(int(t,0) for t in l.split()) for l in open("strong.txt")]==list(make())
print("All certificate rows reproduced.")
for m in (10,16,32,64,71,100,128,256,512,1023,1024):
    print(m,words(m)+m+3)
PY
