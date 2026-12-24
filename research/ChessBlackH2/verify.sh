#!/usr/bin/env bash
# Clean build with Lean and Mathlib v4.33.1 on LEAN_PATH.
set -euo pipefail
cd "$(dirname "$0")"
base=../ChessReset118
python3 "$base/compare_source.py"
python3 - <<'PY'
from pathlib import Path
import hashlib
b=Path("lean/OMAReductions/R_wp_first_move_advantage_in_chess_R2.lean").read_bytes()
assert hashlib.sha1(f"blob {len(b)}\0".encode()+b).hexdigest()=="737f9f662625fd1aceaedd7e796f78d20585f771"
for n,key in [(1,"7066d81dbc1755e0b9b6281f96028caec34878ae"),(3,"77ce533a85c049ade3dec00484f38a3da5be8ce3")]:
    b=Path(f"lean/OMAReductions/R_wp_first_move_advantage_in_chess_R{n}.lean").read_bytes()
    b=b.replace(b"import Mathlib.Data.Fintype.Pi\nimport Mathlib.Data.Fintype.BigOperators\n",b"")
    assert hashlib.sha1(f"blob {len(b)}\0".encode()+b).hexdigest()==key
print("R2 matches the official blob. R1 and R3 match after removing two local imports.")
PY
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
mkdir -p "$out/OMAStatements"
rules=OMAStatements/S_wp_first_move_advantage_in_chess
case "${1:-}" in
  "") cp "$base/lean/$rules.lean" "$out/$rules.lean";;
  --full) cp "$base/upstream/wp-first-move-advantage-in-chess.lean" "$out/$rules.lean";;
  *) echo 'Usage: bash verify.sh [--full]' >&2; exit 2;;
esac
cp "$base"/lean/{ChessHistorySearch,ChessBlockBudget,ChessSameMoves,ChessClock*}.lean "$out/"
cp ../ChessFirstCapture/lean/{Geometry,Model,Arrival,Counter,Shuttle,Frontier,Thirty}.lean "$out/"
cp ../ChessTwoCaptures/lean/*.lean "$out/"
cp -r lean/OMAReductions "$out/"
cp counter/Prefix.lean lean/*.lean "$out/"
cd "$out"
export LEAN_PATH="$PWD:${LEAN_PATH:-}"
export LEAN_NUM_THREADS=1
lean --version
lean -j1 -o "$rules.olean" "$rules.lean"
for m in OMAReductions/R_wp_first_move_advantage_in_chess_R{1,2,3} Prefix ChessHistorySearch ChessBlockBudget \
  ChessClockAttack ChessClockRegions ChessSameMoves ChessClockSame ChessClockRepetition ChessClockDefense ChessClockRoot \
  BlackH2 Duel Lines KnightTest OtherReductions Geometry Model Arrival Counter Shuttle Frontier Thirty \
  MoveEffect Base Early Forbidden Geometry2 NoHit Layout Inbound Crown Quiet Response Take Check \
  Start Transit Strategy EarlyReply SearchBridge OwnCaptures OwnOpening SharpOwn SharpKeys SharpWhiteKeys SharpWhite SharpOutcome BlackCaptures \
  ForcedOwn ForcedPrefix ForcedBlack ForcedWhite ForcedBlackKey ForcedWhiteKey ForcedHistory ForcedComplete Audit; do
  echo "$m"
  lean -j1 -o "$m.olean" "$m.lean" | tee "$m.log"
  if grep -Eq 'sorryAx|declaration uses .sorry.|error:|native_decide|Lean.ofReduceBool' "$m.log"; then exit 1;fi
done
python3 - <<'PY'
from pathlib import Path
import re
sources=["Audit"]
logs='\n'.join(Path(n+'.log').read_text() for n in sources)
checks=dict(re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]",logs))
wanted={'BlackH2.'+n for n in 'exact_nonloss exact_horizon exact_R1 exact_R3 counterexample_prefix seven_positions finite_test Knights.short_line Knights.restrict_white exact_counterexample test_each test_all test_counterexample single_lines finite_cover first_black_capture exact_black_captures'.split()}|{'OwnCaptures.no_mate_after_fifteen','OwnCaptures.Sharp.sharp','OwnCaptures.Forced.complete'}
assert wanted <= checks.keys(), wanted-checks.keys()
for n in wanted:
    assert set(re.split(r',\s*',checks[n])) <= {'propext','Classical.choice','Quot.sound'}, n
print(f'OK. {len(wanted)} axiom reports checked.')
PY
