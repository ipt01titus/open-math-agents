#!/usr/bin/env bash
set -euo pipefail
unset PYTHONOPTIMIZE
cd "$(dirname "$0")"
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
sha256sum --quiet -c SHA256SUMS
python3 search/bridges.py
python3 search/count.py > "$out/audit"
diff -u logs/audit.log "$out/audit"
tail -2 "$out/audit"
if [[ ${1:-} == --quick ]];then exit 0;fi
compile(){
  g++ -std=c++17 -O3 -march=native -I../ChessBlackFive/search -I../ChessBlackNine/search -I../ChessBlackTen/search "$1" -o "$out/$2"
}
run(){
  local log=$1
  shift
  echo "Checking $log"
  "$out/$@" > "$out/$log.log" 2>"$out/trace" || { tail "$out/trace";exit 1; }
  diff -u "logs/$log.log" "$out/$log.log"
}
compile ../ChessBlackTen/search/edge3.cpp edge
for f in early pair deep carry transfer queen duo;do compile "search/$f.cpp" "$f";done
for p in 25-0-31 30-0-20 30-21-22 30-23-31;do
  IFS=- read -r t l h <<< "$p"
  run "$p" edge "$t" "$l" "$h"
done
for p in 24-0-32 26-0-32 25-31-32 30-20-21 30-22-23 30-31-32;do
  IFS=- read -r t l h <<< "$p"
  run "d$p" deep "$t" "$l" "$h"
done
for t in 27 28 29 31;do
  run "c$t" carry "$t"
  run "i$t" early "$t" 0 32 3 3
done
run pair pair
run queen queen
run duo duo
run q31 early 31 29 32 2 2
for t in 24 26 27 28 29 30;do
  hi=32
  if [[ $t == 28 ]];then hi=31;fi
  run "t$t" early "$t" 0 "$hi" 2 2
done
for t in 16 23 24 25 26 27 28 29 30 31;do
  case "$t" in
    27|28|31) run "w$t" transfer "$t" ;;
    *) run "w$t" early "$t" 0 32 2 3 ;;
  esac
done
