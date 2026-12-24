#!/usr/bin/env bash
# Run in a Lean 4.33.1 environment with Mathlib v4.33.1 on LEAN_PATH.
set -euo pipefail
cd "$(dirname "$0")"
python3 compare_source.py
case "${1:-}" in
  "") upstream=0 ;;
  --full) upstream=1 ;;
  *) echo 'Usage: bash verify.sh [--full]' >&2; exit 2 ;;
esac
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
cp -R lean/. "$out/"
if ((upstream)); then
  cp upstream/wp-first-move-advantage-in-chess.lean "$out/OMAStatements/S_wp_first_move_advantage_in_chess.lean"
fi
cd "$out"
export LEAN_PATH="$PWD:${LEAN_PATH:-}"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
lean --version
lean -o OMAStatements/S_wp_first_move_advantage_in_chess.olean OMAStatements/S_wp_first_move_advantage_in_chess.lean
for m in ChessHistorySearch ChessClockAttack ChessClockRegions ChessSameMoves ChessClockSame ChessClockRepetition ChessClockDefense ChessClockRoot ChessBlockBudget ChessResetBlocks ChessResetDual ChessResetRace ChessResetOpening ChessResetBoundary; do
  echo "$m"
  lean -o "$m.olean" "$m.lean" | tee "$m.log"
  if grep -Eq 'sorryAx|declaration uses .sorry.|error:' "$m.log"; then exit 1;fi
done
python3 - <<'PY'
from pathlib import Path
import re
all_logs='\n'.join(p.read_text() for p in Path('.').glob('ChessReset*.log'))
names={'ChessResetBlocks.root_blocks','ChessResetBlocks.exact118','ChessResetDual.refutation','ChessResetRace.race_sound','ChessResetRace.exact_strict','ChessResetRace.sufficient','ChessResetOpening.white_two','ChessResetOpening.black_two','ChessResetBoundary.fails'}
reports=dict(re.findall(r"'(ChessReset[^']+)' depends on axioms: \[(.*?)\]",all_logs))
assert names==set(reports), reports
for key,r in reports.items():
    assert set(r.split(', ')) <= {'propext','Quot.sound','Classical.choice'},(key,r)
print('All nine research theorem checks passed.')
PY
