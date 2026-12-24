#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
export PYTHONDONTWRITEBYTECODE=1
python3 verify.py
python3 table.py | diff -u ../lean/FortressTable.lean -
python3 examples.py | diff -u examples.pgn -
python3 fourth.py
bash crosscheck.sh | tee "$tmp/cross"
if [[ "${1:-}" = --compare ]]; then
  python3 counts.py | tee "$tmp/by-color"
  head -2 "$tmp/cross" | diff -u - "$tmp/by-color"
fi
