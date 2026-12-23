set -eu
sha256sum -c SHA256SUMS
lean DT.lean
python3 audit.py
