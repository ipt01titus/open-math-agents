#!/usr/bin/env bash
# Run from the research checkout. No shared process caches.
set -euo pipefail
cd "$(dirname "$0")"
case "${1:-}" in
  ""|--quick) ;;
  *) echo 'Usage: bash late.sh [--quick]' >&2; exit 2 ;;
esac
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
build(){
  "${CXX:-g++}" -std=c++17 -O3 -march=native -I ../ChessBlackNine/search -I ../ChessBlackFive/search "$1" -o "$out/$2"
}
replay(){
  local log=$1
  shift
  echo "Checking late $log"
  "$@" >"$out/$log.log"
  diff -u "logs/late-$log.log" "$out/$log.log"
}
if [[ -z ${1:-} ]]; then
  for s in hit quiet3 omitted; do build "search/$s.cpp" "$s"; done
  build ../ChessBlackNine/search/three.cpp three
  for n in 5 6; do
    "$out/three" "$n" a7 g7 h7 c6 d6 >"$out/three$n.log"
    grep "^$n " ../ChessBlackNine/logs/three.log >"$out/saved$n.log"
    diff -u "$out/saved$n.log" "$out/three$n.log"
  done
  for t in b7 f6 e6; do replay "$t" "$out/hit" "$t"; done
  replay b6 "$out/quiet3" 17 10
  replay g6 "$out/quiet3" 22 15
  replay h6 "$out/quiet3" 23 14
  replay alt23 "$out/omitted" 23
  for t in 16 24 25 26 27 28 29 30 31; do replay "$t" "$out/omitted" "$t"; done
fi
unset PYTHONOPTIMIZE
replay audit python3 search/auditlate.py
