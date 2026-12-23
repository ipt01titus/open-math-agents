set -eu
sha256sum -c SHA256SUMS
lean Clock.lean
python3 rates.py
python3 controls.py
python3 confirm.py
python3 - <<'PY'
from generate import make
with open('periods.txt') as f:
    assert [tuple(int(t,0) for t in l.split()) for l in f] == list(make())
print("All certificate rows reproduced")
PY
