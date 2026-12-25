#!/usr/bin/env bash
# Also run late.sh to replay the omitted.cpp 31 certificate for waiting.
set -euo pipefail
cd "$(dirname "$0")"
case "${1:-}" in
  ""|--quick) ;;
  *) echo "Usage: bash h5.sh [--quick]" >&2; exit 2 ;;
esac
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
if [[ -z ${1:-} ]]; then
  for s in h5concrete h5gate; do
    echo "Checking $s"
    "${CXX:-g++}" -std=c++17 -O3 -march=native -I ../ChessBlackNine/search -I ../ChessBlackFive/search "search/$s.cpp" -o "$out/$s"
    "$out/$s" >"$out/$s.log"
    diff -u "logs/$s.log" "$out/$s.log"
  done
fi
unset PYTHONOPTIMIZE
echo "Checking audith5"
python3 search/audith5.py >"$out/audith5.log"
diff -u logs/audith5.log "$out/audith5.log"
