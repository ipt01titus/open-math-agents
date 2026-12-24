#!/usr/bin/env bash
# The setup and final policy are verified independently of the early additions.
set -euo pipefail
cd "$(dirname "$0")"
base=${BASE:-../../ChessFourCaptures/experiment}
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
bash ../double/check.sh
for name in covered audit_early EarlyFive;do
  g++ -std=c++17 -O3 -I"$base" "$name.cpp" -o "$tmp/$name"
done
for n in 16 16b 18 20;do
  plan="../double/plan$n.txt"
  "$tmp/covered" "$plan" "$tmp/pairs" > "$tmp/rows"
  "$tmp/audit_early" "$plan" "$tmp/pairs" "$tmp/rows" | tee "$tmp/report"
  diff -u "coverage$n.log" "$tmp/report"
  if [[ -n ${OUT:-} ]]; then
    mkdir -p "$OUT"
    cp "$tmp/pairs" "$OUT/pairs$n.txt"
    cp "$tmp/rows" "$OUT/rows$n.txt"
  fi
done
"$tmp/EarlyFive" | tee "$tmp/EarlyFive.log"
diff -u EarlyFive.log "$tmp/EarlyFive.log"
python3 check_nocap.py | tee "$tmp/none.log"
diff -u check_nocap.log "$tmp/none.log"
