#!/usr/bin/env bash
# Run with assertions enabled. No game data is downloaded.
set -euo pipefail
cd "$(dirname "$0")"
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
compiler=(g++ -std=c++17 -O3 -march=native)
if [[ ${SANITIZE:-0} == 1 ]]; then
    compiler+=(-fsanitize=undefined -fno-sanitize-recover=all)
fi
runcheck() {
  local name=$1 source=$2 result=$3
  "${compiler[@]}" "$source" -o "$out/$name"
  "$out/$name" >"$out/$name.log" 2>"$out/$name.trace" || {
    tail -25 "$out/$name.trace" >&2
    return 1
  }
  diff -u "$result" "$out/$name.log"
  echo "$name OK"
}
localtests() {
  python3 checks/recount.py >"$out/counts"
  diff -u checks/recount.log "$out/counts"
  python3 example/trap.py >"$out/trap.log"
  "${compiler[@]}" example/trap.cpp -o "$out/trap"
  "$out/trap" >>"$out/trap.log"
  diff -u checks/trap.log "$out/trap.log"
  echo 'Opening counts and example OK'
  runcheck late search/late.cpp checks/late.log
  for x in rankproof extra counts turnfive; do
    runcheck "$x" "optional/$x.cpp" "optional/$x.log"
  done
}
early() {
  "${compiler[@]}" early/pawn_early.cpp -o "$out/pawn"
  "${compiler[@]}" early/second_pieces.cpp -o "$out/pieces"
  for turn in 2 3 4 5; do "$out/pawn" "$turn"; done >"$out/pawn.log"
  diff -u checks/pawn.log "$out/pawn.log"
  echo 'Pawn entries OK'
  for batch in 1 2 3 4; do "$out/pieces" "$batch"; done >"$out/pieces.log"
  diff -u checks/pieces.log "$out/pieces.log"
  echo 'Turn two OK'
}
prefix() {
  local turn=$1 depth=4
  if [[ $turn = 5 ]]; then depth=2; fi
  "${compiler[@]}" -DTURN="$turn" search/prefix.cpp -o "$out/p$turn"
  "$out/p$turn" "$((turn-1))" 2 "$depth" >"$out/$turn.log" 2>"$out/$turn.trace" || {
    tail -25 "$out/$turn.trace" >&2
    return 1
  }
  grep -A6 "^First landing on White turn $turn$" checks/captures.log | diff -u - "$out/$turn.log"
  echo "Turn $turn OK"
}
case "${1:-all}" in
  local) localtests ;;
  early) early ;;
  3|4|5) prefix "$1" ;;
  all) localtests; early; for turn in 3 4 5; do prefix "$turn"; done ;;
  *) echo 'Usage: bash replay.sh [local|early|3|4|5|all]' >&2; exit 2 ;;
esac
