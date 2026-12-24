#!/usr/bin/env bash
# Run from the checkout with g++ >= 12, python3 and chess 1.11.2.
set -euo pipefail
cd "$(dirname "$0")"
base=$(cd ../ChessBlackFive && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
export PYTHONDONTWRITEBYTECODE=1
unset PYTHONOPTIMIZE
inc=(-O3 -march=native -std=c++17 -I"$base/search" -Ilate)
run_crossings(){
  g++ "${inc[@]}" crossings/two.cpp -o "$tmp/two"
  "$tmp/two" > "$tmp/two.log"
  diff -u logs/two.log "$tmp/two.log"
  python3 crossings/count.py > "$tmp/count.log"
  diff -u logs/count.log "$tmp/count.log"
  cat "$tmp/two.log" "$tmp/count.log"
}
run_late(){
  g++ "${inc[@]}" late/reserves.cpp -o "$tmp/reserves"
  "$tmp/reserves" > "$tmp/reserves.log"
  diff -u late/reserves.log "$tmp/reserves.log"
  tail -1 "$tmp/reserves.log"
}
run_narrow(){
  g++ "${inc[@]}" late/e6.cpp -o "$tmp/e6"
  g++ "${inc[@]}" -DNARROW_E6 early/captures.cpp -o "$tmp/early_e6"
  {
    for caseid in a8R c8R c8N;do "$tmp/e6" "$caseid";done
    for turn in 4 5;do "$tmp/early_e6" "$turn" 20;done
  } > "$tmp/e6.log"
  diff -u logs/e6.log "$tmp/e6.log"
  cat "$tmp/e6.log"
}
run_examples(){
  g++ "${inc[@]}" examples/tail.cpp -o "$tmp/tail"
  {
    python3 examples/check.py "$tmp/uci"
    "$tmp/tail" < "$tmp/uci"
  } > "$tmp/examples.log"
  diff -u logs/examples.log "$tmp/examples.log"
  cat "$tmp/examples.log"
}
run_early(){
  bash early/replay_early.sh "$base"
}
run_captures(){
  bash early/replay_captures.sh "$PWD/late"
}
case "${1:-all}" in
  crossings) run_crossings ;;
  early) run_early ;;
  captures) run_captures ;;
  late) run_late ;;
  e6) run_narrow ;;
  examples) run_examples ;;
  all) run_crossings; run_early; run_captures; run_late; run_narrow; run_examples ;;
  *) exit 2 ;;
esac
