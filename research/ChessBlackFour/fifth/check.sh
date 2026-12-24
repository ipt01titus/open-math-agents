#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
base=${BASE:-../../ChessFourCaptures/experiment}
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
g++ -std=c++17 -O3 "$base/check5.cpp" -o "$tmp/check"
"$tmp/check" "$base/local.txt" "$base/roots.txt"
"$tmp/check" fifth.txt roots.txt
g++ -std=c++17 -O3 -I"$base" audit.cpp -o "$tmp/audit"
"$tmp/audit" "$base/local.txt" fifth.txt > "$tmp/transfers"
wc -l < "$tmp/transfers"
grep '^4 ' "$tmp/transfers"
grep -F 'R...KBN.PPPQPPPP..NPB... g3' "$tmp/transfers"
if [[ -n ${OUT:-} ]]; then cp "$tmp/transfers" "$OUT"; fi
python3 fifth.py "$base"
