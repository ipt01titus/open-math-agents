#!/usr/bin/env bash
# Important corrected tests. OPEN and UNKNOWN are intentionally possible.
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
cd "$here/.."
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
flags=(-std=c++17 -O3 -DNO_LAST_PRUNE -DMANY_INTRUDERS -DINJECTIVE_COVER -IChessBlackSeventeen/search -IChessBlackFive/search -IChessBlackTwelve/search -IChessBlackThirteen/search)
for prog in last_target_regression trail19 nd8_partition nd8_wait charged_exact; do
  g++ "${flags[@]}" "$here/search/$prog.cpp" -o "$tmp/$prog"
done
"$tmp/last_target_regression"
"$tmp/trail19" 1 0 12000000 1 18,3 || test $? = 1
for q in 38 47; do
  for k in 00 01; do
    awk '$1=="event" {print $3,$4,$5,$6}' "$here/logs/nd8/nd8gap-$k-$q.log" | "$tmp/nd8_partition" "$q" 4 12000000 0 || test $? = 1
  done
  echo '2 -1 24 4' | "$tmp/nd8_partition" "$q" 4 12000000 0 || test $? = 1
  for s in 36 43; do
    echo '2 -1 26 1' | "$tmp/nd8_partition" "$q" 2 12000000 0 "$s" || test $? = 1
  done
done
"$tmp/charged_exact" 30000000 0 < "$here/logs/nd8/parents-all.txt"
"$tmp/charged_exact" 30000000 1 < "$here/logs/nd8/parents-all.txt"
