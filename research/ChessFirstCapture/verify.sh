#!/usr/bin/env bash
# Place this directory next to ChessReset118, with Mathlib on LEAN_PATH.
set -euo pipefail
cd "$(dirname "$0")"
base=../ChessReset118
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
cp lean/*.lean "$out/"
(
  cd "$out"
  export LEAN_PATH="$PWD:${LEAN_PATH:-}"
  export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
  lean --version
  lean -o "$rules.olean" "$rules.lean"
  for m in ChessHistorySearch ChessBlockBudget Geometry Model Arrival Counter Shuttle Frontier Thirty Sharpness LineLive PolicyLine Separation Exit; do
    echo "$m"
    lean -o "$m.olean" "$m.lean" | tee "$m.log"
    if grep -Eq 'sorryAx|declaration uses .sorry.|error:' "$m.log"; then exit 1;fi
  done
  python3 - <<'PY'
from pathlib import Path
import re
all_logs='\n'.join(p.read_text() for p in Path('.').glob('*.log'))
names={'FirstCapture.'+n for n in ('protectedKing noLanding counter shuttle exact_root escape_safe shield_escape capture_frontier stage_one exact_at exact_thirty weaker separation distinguish necessary_exit').split()}
names.update({'ChessShuttle.'+n for n in 'prefix_ok forced unique live lost_at_check sharp'.split()})
reports=dict(re.findall(r"'((?:FirstCapture|ChessShuttle)\.[^']+)' depends on axioms: \[(.*?)\]",all_logs))
assert names==set(reports), reports
for key,r in reports.items():
    assert set(r.split(', ')) <= {'propext','Quot.sound','Classical.choice'},(key,r)
print(f'All {len(names)} research theorem checks passed.')
PY
)
python3 -B experiment/wall.py > "$out/result.txt"
diff -u experiment/result.txt "$out/result.txt"
python3 -B experiment/limit.py > "$out/limit.txt"
diff -u experiment/limit.txt "$out/limit.txt"
echo 'Local geometry and both shorter lines reproduced.'
