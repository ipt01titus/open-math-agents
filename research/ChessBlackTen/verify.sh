#!/usr/bin/env bash
# Run from the checkout with Lean and Mathlib v4.33.1 on LEAN_PATH.
# --built reuses the already checked imports through Thirty and BlackH2.
set -euo pipefail
cd "$(dirname "$0")"
case "${1:-}" in
  ""|--built) ;;
  *) echo 'Usage: bash verify.sh [--built]' >&2; exit 2;;
esac
base=../ChessReset118
four=../ChessBlackFour/lean
eight=../ChessBlackEight
logs="$PWD/logs"
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
rules=OMAStatements/S_wp_first_move_advantage_in_chess
r2=OMAReductions/R_wp_first_move_advantage_in_chess_R2
python3 "$base/compare_source.py"
python3 - "../ChessBlackH2/lean/$r2.lean" <<'PY'
from pathlib import Path
import hashlib,sys
b=Path(sys.argv[1]).read_bytes()
assert hashlib.sha1(f"blob {len(b)}\0".encode()+b).hexdigest()=="737f9f662625fd1aceaedd7e796f78d20585f771"
print("R2 matches the official blob.")
PY
if [[ ${1:-} != --built ]]; then
  mkdir -p "$out/OMAStatements" "$out/OMAReductions"
  cp "$base/lean/$rules.lean" "$out/$rules.lean"
  cp "../ChessBlackH2/lean/$r2.lean" "$out/$r2.lean"
  cp "$base"/lean/{ChessBlockBudget,ChessHistorySearch,ChessClock*,ChessSameMoves}.lean "$out/"
  cp ../ChessBlackH2/lean/BlackH2.lean "$out/"
  cp ../ChessFirstCapture/lean/{Geometry,Model,Arrival,Shuttle,Counter,Frontier,Thirty}.lean "$out/"
fi
# Landings needs only Region and original from Initial. Extract their
# complete source text. This omits the independent four-move proof.
{
  echo 'import BlackH2'
  echo 'import Thirty'
  echo 'namespace BlackFour'
  echo 'open OMA.S_wp_first_move_advantage_in_chess'
  sed -n '/^def Region /,/^theorem original /p' "$four/Initial.lean"
  echo 'end BlackFour'
} >"$out/Initial.lean"
grep -q '^def Region ' "$out/Initial.lean"
grep -q '^theorem original .*:= Iff.rfl$' "$out/Initial.lean"
cp "$four/Landings.lean" ../ChessBlackFive/lean/FifthSplit.lean "$eight/lean/Cut.lean" "$out/"
cutlog="$PWD/$eight/logs/Cut.log"
cp ../ChessBlackNine/lean/TwoStrikes.lean lean/ThreeStrikes.lean "$out/"
twolog="$PWD/../ChessBlackNine/logs/TwoStrikes.log"
cd "$out"
export LEAN_PATH="$PWD:${LEAN_PATH:-}"
export LEAN_NUM_THREADS=1
lean --version
build(){
  local m=$1
  echo "$m"
  lean -j1 -o "$m.olean" "$m.lean" >"$m.log" || { cat "$m.log"; exit 1; }
  if grep -Eq 'sorryAx|declaration uses .sorry.|error:|native_decide|Lean.ofReduceBool' "$m.log"; then
    cat "$m.log"
    exit 1
  fi
}
if [[ ${1:-} != --built ]]; then
  # The upstream statement includes the open main theorem. The axiom
  # checks below exclude any use of its placeholder by these results.
  lean -j1 -o "$rules.olean" "$rules.lean"
  for m in "$r2" ChessBlockBudget ChessHistorySearch ChessClockAttack ChessSameMoves \
    ChessClockSame ChessClockRepetition ChessClockDefense ChessClockRegions ChessClockRoot \
    BlackH2 Geometry Model Arrival Shuttle Counter Frontier Thirty; do build "$m"; done
fi
for m in Initial Landings FifthSplit Cut; do build "$m"; done
diff -u "$cutlog" Cut.log
cat Cut.log
build TwoStrikes
diff -u "$twolog" TwoStrikes.log
cat TwoStrikes.log
build ThreeStrikes
diff -u "$logs/ThreeStrikes.log" ThreeStrikes.log
cat ThreeStrikes.log
