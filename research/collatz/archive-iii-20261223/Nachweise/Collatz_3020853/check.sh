set -eu
sha256sum -c SHA256SUMS
lean Lag.lean
lean Sieve.lean
python3 finite.py
python3 check.py
python3 count.py
