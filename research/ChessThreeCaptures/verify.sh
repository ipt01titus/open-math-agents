#!/usr/bin/env bash
# Run with Lean 4.33.1 and the pinned Mathlib on LEAN_PATH.
set -euo pipefail
cd "$(dirname "$0")"
base=../ChessReset118
prev=../ChessFirstCapture
two=../ChessTwoCaptures
python3 "$base/compare_source.py"
case "${1:-}" in
  "") full=0 ;;
  --full) full=1 ;;
  *) echo 'Usage: bash verify.sh [--full]' >&2; exit 2 ;;
esac
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
mkdir -p "$out/OMAStatements"
rules=OMAStatements/S_wp_first_move_advantage_in_chess
if ((full)); then
  cp "$base/upstream/wp-first-move-advantage-in-chess.lean" "$out/$rules.lean"
else
  cp "$base/lean/$rules.lean" "$out/$rules.lean"
fi
cp "$base/lean/ChessHistorySearch.lean" "$base/lean/ChessBlockBudget.lean" "$out/"
cp "$prev"/lean/{Geometry,Model,Arrival,Counter,Shuttle,Frontier,Thirty}.lean "$out/"
cp "$two"/lean/*.lean lean/*.lean CheckResults.lean audit.py "$out/"
cd "$out"
export LEAN_PATH="$PWD:${LEAN_PATH:-}"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
lean --version
lean -o "$rules.olean" "$rules.lean"
for m in ChessHistorySearch ChessBlockBudget Geometry Model Arrival Counter Shuttle Frontier Thirty \
         MoveEffect Base Early Forbidden Geometry2 NoHit Layout Inbound Crown Quiet Response Take Check \
         Start Transit Strategy Certificate FortressBase FortressEscape FortressInbound FortressReply \
         Approach EarlyContact FortressTable FortressCheck Fortress Opening Fourth; do
  echo "$m"
  lean -o "$m.olean" "$m.lean" | tee "$m.log"
  if grep -Eq 'sorryAx|declaration uses .sorry.|error:' "$m.log"; then exit 1;fi
done
lean CheckResults.lean | tee results.log
python3 audit.py results.log
