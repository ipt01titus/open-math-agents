#!/usr/bin/env bash
# g++ with C++17 and python-chess. Run from a checkout including ChessBlackFive.
set -euo pipefail
cd "$(dirname "$0")"
case "${1:-}" in
  ""|--quick) ;;
  *) echo "Usage: bash replay.sh [--quick]" >&2; exit 2;;
esac
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
build(){
  "${CXX:-g++}" -std=c++17 -O3 -march=native -I ../ChessBlackFive/search "search/$1.cpp" -o "$out/$1"
}
compare(){
  local log=$1
  shift
  "$@" | tee "$out/$log.log"
  diff -u "logs/$log.log" "$out/$log.log"
}
build opening
for i in 2 3 other;do compare op$i "$out/opening" "$i";done
for name in middle early extension late advanced;do
  build "$name"
  compare "$name" "$out/$name"
done
if [[ ${1:-} != --quick ]];then
  build queen
  for i in 0 1;do
    for j in {1..10};do "$out/queen" "$i" "$j";done
  done > "$out/queen.log"
  "$out/queen" 1 11 >> "$out/queen.log"
  diff -u logs/queen.log "$out/queen.log"
  cat "$out/queen.log"
else
  echo 'Skipping the C++ queen searches. Python uses the stored list.'
fi
compare check python3 search/check.py
