set -eu
sha256sum -c SHA256SUMS
lean DM.lean
lean Farey.lean
python3 phase.py
python3 audit.py > table.new
cmp table table.new
python3 verify.py
python3 - <<'PY'
from five import build
with open('proof.txt') as f:
    assert [tuple(map(int,line.split())) for line in f]==list(build())
print("All rows regenerated successfully.")
PY
