#!/usr/bin/env bash
# Commands are run in separate processes to keep proof caches independent.
set -euo pipefail
cd "$(dirname "$0")"
case "${1:-}" in
  ""|--quick|--tactics) ;;
  *) echo 'Usage: bash replay.sh [--quick|--tactics]' >&2; exit 2 ;;
esac
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
build(){
  "${CXX:-g++}" -std=c++17 -O3 -march=native -I ../ChessBlackFive/search "search/$1.cpp" -o "$out/$1"
}
test_log(){
  local log=$1
  shift
  echo "Checking $log"
  "$@" >"$out/$log.log"
  diff -u "logs/$log.log" "$out/$log.log"
}
list_tests(){
  local name=$1
  while read -r entry rest; do
    echo "$name $entry" >&2
    "$out/$name" "${entry%.}"
  done <"logs/$name.log" >"$out/$name.log"
  diff -u "logs/$name.log" "$out/$name.log"
}
if [[ ${1:-} != --quick ]]; then
  for s in recapture centre c6; do build "$s"; done
  list_tests recapture
  test_log centre "$out/centre"
  test_log c6 "$out/c6"
fi
if [[ -z ${1:-} ]]; then
  for s in opening after pair groups front bridge transfer take middle develop quiet extra rook h5 late; do build "$s"; done
  for n in 2 3; do
    test_log "op$n" "$out/opening" "$n"
    test_log "early$n" "$out/pair" "$n"
  done
  for s in after middle develop rook h5 late; do test_log "$s" "$out/$s"; done
  for t in b6 g6; do test_log "$t" "$out/quiet" "$t"; done
  for t in e6 f7; do test_log "extra$t" "$out/extra" "$t"; done
  while read -r turn entry rest; do
    echo "groups $turn $entry" >&2
    "$out/groups" "$turn" "$entry"
  done <logs/groups.log >"$out/groups.log"
  diff -u logs/groups.log "$out/groups.log"
  test_log fh5 "$out/front" h5
  for t in a6 b5; do test_log "d$t" "$out/bridge" "$t"; done
  list_tests transfer
  list_tests take
  build three
  {
    "$out/three" 4 a7 h7 d6
    "$out/three" 5 a7 g7 h7 c6 d6
    "$out/three" 6 a7 g7 h7 c6 d6
  } >"$out/three.log"
  diff -u logs/three.log "$out/three.log"
fi
unset PYTHONOPTIMIZE
for s in checkearly priorcheck geometry count; do test_log "$s" python3 "search/$s.py"; done
echo 'Selected checks passed.'
