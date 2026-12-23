set -eu
sha256sum -c SHA256SUMS
lean DR.lean
python3 audit.py
