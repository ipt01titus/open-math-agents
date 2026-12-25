#!/usr/bin/env bash
# Requires late.sh and h5.sh for the position after 5...Qd7 on a wait.
set -euo pipefail
cd "$(dirname "$0")"
case "${1:-}" in
  ""|--quick) ;;
  *) echo "Usage: bash h4.sh [--quick]" >&2; exit 2 ;;
esac
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
build(){
  "${CXX:-g++}" -std=c++17 -O3 -march=native -I ../ChessBlackNine/search -I ../ChessBlackFive/search "search/$1.cpp" -o "$out/$1"
}
replay(){
  local log=$1
  shift
  echo "Checking $log"
  "$@" >"$out/$log.log"
  diff -u "logs/$log.log" "$out/$log.log"
}
if [[ -z ${1:-} ]]; then
  for s in h4wait h4list h4upper exact4; do build "$s"; done
  replay h4wait "$out/h4wait"
  for t in 13 20 21 17; do replay "h4exact$t" "$out/exact4" 31 "$t" 1; done
  replay h4list "$out/h4list" 8 9 14 15
  replay h4upper "$out/h4upper" 30 29 28 27 26 25 23 22 19 18
fi
unset PYTHONOPTIMIZE
replay audith4 python3 search/audith4.py
