set -eu
sha256sum -c SHA256SUMS
lean DU.lean
python3 audit.py
