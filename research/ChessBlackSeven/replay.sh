#!/usr/bin/env bash
set -euo pipefail
unset PYTHONOPTIMIZE
export PYTHONDONTWRITEBYTECODE=1
cd "$(dirname "$0")"
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
base=../ChessBlackFive/search
for exe in early late; do
  g++ -std=c++17 -O3 -march=native -I"$base" "search/$exe.cpp" -o "$out/$exe"
done
{
  for t in 4 5; do "$out/early" "$t"; done
  for c in a8R c8R c8N; do "$out/late" "$c"; done
} | tee "$out/run.log"
diff -u logs/e6.log "$out/run.log"
for test in check audit;do
  python3 "search/$test.py" | tee "$out/$test.log"
  diff -u "logs/$test.log" "$out/$test.log"
done
if [[ ${1:-} == --with-base ]]; then
  for stage in local early; do bash ../ChessBlackFive/replay.sh "$stage"; done
  for stage in early captures late; do bash ../ChessBlackSix/replay.sh "$stage"; done
fi
