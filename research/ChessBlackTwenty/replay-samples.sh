#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
t="$(mktemp -d)"
trap 'rm -rf "$t"' EXIT
g++ -std=c++17 -O3 -IChessBlackFive/search ChessBlackNineteen/search/charged_exact.cpp -o "$t/exact"
g++ -std=c++17 -O3 -IChessBlackFive/search ChessBlackTwenty/experiments/legal_dump.cpp -o "$t/legals"
python ChessBlackTwenty/experiments/nd8_samples.py "$t/samples" 360
python ChessBlackTwenty/audit_samples.py --engine "$t/legals"
for d in 3 4; do
  "$t/exact" 1000000 0 < "$t/samples/mates$d.txt" > "$t/d$d-w0.log"
  "$t/exact" 10000000 1 < "$t/samples/mates$d.txt" > "$t/d$d-w1.log"
  for w in 0 1; do
    echo "$d upper left; $w additional lower moves"
    awk '{print $7}' "$t/d$d-w$w.log" | sort | uniq -c
    test "$(grep -c ' SAFE ' "$t/d$d-w$w.log")" = "$(wc -l < "$t/samples/mates$d.txt")"
  done
done
"$t/exact" 3000000 2 < "$t/samples/mates3.txt" > "$t/d3-w2.log"
awk '{print $7}' "$t/d3-w2.log" | sort | uniq -c
