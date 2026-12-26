#!/usr/bin/env bash
# Run from any directory inside the checked-out research branch.
# A no-argument invocation checks the Lean proofs and the independent frontiers.
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
lean_check(){
  local tmp
  tmp=$(mktemp)
  "${LEAN_BIN:-lean}" lean/Cover.lean > "$tmp"
  diff -u logs/cover.log "$tmp"
  rm -f "$tmp"
}
audit_check(){
  local tmp
  python3 audit.py
  tmp=$(mktemp)
  python3 cover_example.py > "$tmp"
  diff -u logs/cover-example.log "$tmp"
  rm -f "$tmp"
}
case "${1:---quick}" in
  --lean) lean_check; exit 0;;
  --audit) audit_check; exit 0;;
  --quick) lean_check; audit_check; exit 0;;
  --full|--gaps) ;;
  *) echo "Use --quick, --lean, --audit, --full or --gaps" >&2; exit 2;;
esac
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
build(){
  local bin="$1" source="$2"; shift 2
  "${CXX:-g++}" -std=c++17 -O3 -march=native \
    -I../ChessBlackFive/search -I../ChessBlackNine/search \
    -I../ChessBlackTen/search -I../ChessBlackEleven/search \
    "$@" "search/$source.cpp" -o "$out/$bin"
}
run(){
  local log="$1" status="$2" bin="$3"; shift 3
  echo "$log: $bin $*"
  local got=0
  "$out/$bin" "$@" > "$out/$log" || got=$?
  test "$got" -eq "$status"
  diff -u "logs/$log" "$out/$log"
}
if [ "${1:---quick}" = --gaps ]; then
  build b7 b7
  build b7w b7w
  build detail splitdetail -DWIDE -DLATE_OMITTED
  build Nonly Nonly -DWIDE -DLATE_OMITTED
  build N4 N4 -DWIDE -DLATE_OMITTED
  for k in 3 4; do
    run b7-$k.log 1 b7 "$k"
    if [ -f "logs/b7w-$k.log" ]; then run b7w-$k.log 1 b7w "$k"; fi
  done
  run D3.log 1 detail 20 13 3 0 3 20 21 5
  run G20-1--1.log 1 detail 20 13 3 1 -1 20 21 5
  run N20-0.log 1 Nonly 20 13 3 0 3 20 21 5
  run N20-1.log 1 Nonly 20 13 3 1 -1 20 21 5
  run N4-20-0.log 1 N4 20 13 3 0 3 20 21 5
  exit 0
fi
build directf directf
build directB directB
build mat mat
build fixed fixed
build layer layer
build splitw split -DWIDE -DLATE_OMITTED
build detail splitdetail -DWIDE -DLATE_OMITTED
build gate4 gate4
build d6gate d6gate
build exactf6 exactf6
build earlyhit earlyhit
build earlyd6 earlyd6
build cover_example cover_example
lean_check
run cover-example-cpp.log 0 cover_example
run hit14.log 0 directf 14 5 3
run hit15.log 0 directf 15 7 3
run fast21.log 0 directf 21 12 3
# Some layer tables contain OPEN entries. Their intersection of successful
# type masks, not the exit status alone, determines covered first classes.
for args in "8 18" "18 9" "19 11"; do
  run "lay${args%% *}.log" 0 layer $args 3
done
run alt-19-10-3-2.log 0 mat 19 10 3 2
run alt-19-12-3-2.log 0 mat 19 12 3 2
run alt-8-0-3-2.log 0 fixed 8 0 3 0 2 0
# A nonzero status is required for these full-stock diagnostic ledgers.
# The separate reduced-stock logs close e6 for first N/B/Q, not first R.
run seg20.log 1 splitw 20 13 3 0 -1 0 32 5
run seg20b.log 1 splitw 20 13 3 1 -1 0 32 5
for k in 1 2 4; do
  run D$k.log 0 detail 20 13 3 0 "$k" 20 21 5
  run E6-$k.log 0 detail 20 13 3 1 "$k" 20 21 5
done
for args in "8 18" "18 9" "19 11"; do
  # The first captured queen is also checked with an independent complete phase proof.
  run "mat${args%% *}.log" 0 mat $args 3 4
done
for args in "16 9" "17 10" "22 15" "23 14" "24 18" "26 19" "27 20" "28 18" "29 20" "31 21"; do
  log="quietQ${args%% *}.log"
  if [ -f "logs/$log" ]; then run "$log" 0 mat $args 4 4; fi
done
for args in "14 5 3" "15 7 3" "21 12 3" "24 -2 4" "25 -2 4" "26 -2 4" "29 -2 4" "31 -2 4"; do
  log="B${args%% *}.log"
  if [ -f "logs/$log" ]; then run "$log" 0 directB $args; fi
done
run F31--2-0.log 0 fixed 31 -2 4 0 -1 1
run swap29.log 0 fixed 29 -4 4 1 -1 2
run G21-0--1.log 1 detail 21 12 3 0 -1 0 32 4
for k in 1 2 3 4; do
  for x in 1 3; do run ef$k$x.log 0 exactf6 "$k" "$x" 1; done
done
# The pre-Qd7 phase is sufficient together with the late table; the
# full c6 gate was also completed.
run gate5-18.log 0 gate4 4 18 9 4
head -1 logs/gate5-18.log | diff -u logs/gate5-18-prefix.log -
run early4-15.log 0 gate4 4 15 7 -1
if [ -f logs/gateD6B.log ]; then run gateD6B.log 0 gate4 4 19 10 2; fi
for k in 1 3 4; do run d6-4-$k.log 0 d6gate 4 "$k"; done
run d6-3-4.log 0 d6gate 3 4
while read -r log program turn target origin kind depth; do
  run "$log" 0 "$program" "$turn" "$target" "$origin" "$kind" "$depth"
done < <(python3 - <<'PY'
import json
for c in json.load(open('cases.json'))['earlyhit']:
    print(c['log'], c.get('program','earlyhit'), *c['args'])
PY
)
audit_check
