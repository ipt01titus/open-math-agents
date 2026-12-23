set -eu
sha256sum -c SHA256SUMS
lean DS.lean
python3 check.py
