#!/usr/bin/env bash
# Lean 4.33.1. Put the pinned Mathlib on LEAN_PATH using absolute paths.
# Use --full with a full build of Mathlib to keep the upstream import.
set -euo pipefail
cd "$(dirname "$0")"
base=../ChessReset118
one=../ChessFirstCapture
two=../ChessTwoCaptures
three=../ChessThreeCaptures
case "${1:-}" in
  "") full=0 ;;
  --full) full=1 ;;
  *) echo 'Usage: bash verify.sh [--full]' >&2; exit 2 ;;
esac
if (( $# > 1 )); then echo 'Usage: bash verify.sh [--full]' >&2; exit 2; fi
python3 -E "$base/compare_source.py"
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
rules=OMAStatements/S_wp_first_move_advantage_in_chess
mkdir -p "$out/OMAStatements"
if ((full)); then
  cp "$base/upstream/wp-first-move-advantage-in-chess.lean" "$out/$rules.lean"
else
  cp "$base/lean/$rules.lean" "$out/$rules.lean"
fi
cp "$base"/lean/{ChessHistorySearch,ChessBlockBudget}.lean "$out/"
cp "$one"/lean/{Geometry,Model,Arrival,Counter,Shuttle,Frontier,Thirty}.lean "$out/"
cp "$two"/lean/{MoveEffect,Base,Early,Forbidden,Geometry2,NoHit,Layout,Inbound,Crown,Quiet,Response,Take,Check,Start,Transit,Strategy}.lean "$out/"
cp "$three"/lean/{Certificate,FortressBase,FortressInbound,FortressReply,Approach,EarlyContact}.lean "$out/"
cp lean/{Prologue,Refutation,Five,Masked,Seven}.lean CheckResults.lean audit.py "$out/"
cp checks/seven.log "$out/seven.expected"
cd "$out"
export LEAN_PATH="$PWD:${LEAN_PATH:-}"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
lean --version
# The upstream statement includes its open conjecture. The claims below
# must be independent of that unfinished theorem, checked by audit.py.
lean -o "$rules.olean" "$rules.lean"
build_lean_modules() {
  local m
  for m in "$@"; do
    echo "$m"
    lean -o "$m.olean" "$m.lean" 2>&1 | tee "$m.log"
    if grep -Eq 'sorryAx|declaration uses .sorry.|error:' "$m.log"; then exit 1; fi
  done
}
build_lean_modules ChessHistorySearch ChessBlockBudget Geometry Model Arrival Counter Shuttle Frontier Thirty MoveEffect Base
if [[ "${VERIFY_JOBS:-1}" == 2 ]]; then
  build_lean_modules Start &
  start_pid=$!
else
  build_lean_modules Start
fi
build_lean_modules Early Forbidden Geometry2 NoHit Layout Inbound Crown Quiet Response Take Check \
                   FortressBase FortressInbound FortressReply
if [[ -n "${start_pid:-}" ]]; then wait "$start_pid"; fi
build_lean_modules Transit Strategy Certificate Approach EarlyContact Prologue Refutation Five Masked
lean CheckResults.lean 2>&1 | tee results.log
python3 -E audit.py results.log
# Separate conditional route, independent of the primary proof.
build_lean_modules Seven
diff -u seven.expected Seven.log
