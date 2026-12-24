#!/usr/bin/env bash
# Clean build with Lean and Mathlib v4.33.1 on LEAN_PATH.
set -euo pipefail
cd "$(dirname "$0")"
base=../ChessReset118
python3 "$base/compare_source.py"
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
mkdir -p "$out/OMAStatements" "$out/OMAReductions"
rules=OMAStatements/S_wp_first_move_advantage_in_chess
r2=OMAReductions/R_wp_first_move_advantage_in_chess_R2
case "${1:-}" in
  "") cp "$base/lean/$rules.lean" "$out/$rules.lean";;
  --full) cp "$base/upstream/wp-first-move-advantage-in-chess.lean" "$out/$rules.lean";;
  *) echo 'Usage: bash verify.sh [--full]' >&2; exit 2;;
esac
cp "$base"/lean/{ChessHistorySearch,ChessBlockBudget,ChessSameMoves,ChessClock*}.lean "$out/"
cp ../ChessFirstCapture/lean/{Geometry,Model,Arrival,Counter,Shuttle,Frontier,Thirty}.lean "$out/"
cp ../ChessTwoCaptures/lean/*.lean "$out/"
cp "../ChessBlackH2/lean/$r2.lean" "$out/$r2.lean"
cp ../ChessBlackH2/lean/{BlackH2,EarlyReply,SearchBridge,OwnCaptures,OwnOpening}.lean "$out/"
cp lean/*.lean fifth/*.lean twin/*.lean "$out/"
cd "$out"
python3 - <<'PY'
from pathlib import Path
import hashlib
b=Path("OMAReductions/R_wp_first_move_advantage_in_chess_R2.lean").read_bytes()
assert hashlib.sha1(f"blob {len(b)}\0".encode()+b).hexdigest()=="737f9f662625fd1aceaedd7e796f78d20585f771"
print("R2 matches the official blob.")
PY
export LEAN_PATH="$PWD:${LEAN_PATH:-}"
export LEAN_NUM_THREADS=1
lean --version
# The official statement itself contains the open main theorem.
# Check axiom reports below to ensure there is no dependency on that hole.
lean -j1 -o "$rules.olean" "$rules.lean"
for m in "$r2" ChessHistorySearch ChessBlockBudget ChessClockAttack ChessClockRegions \
  ChessSameMoves ChessClockSame ChessClockRepetition ChessClockDefense ChessClockRoot \
  BlackH2 Geometry Model Arrival Counter Shuttle Frontier Thirty \
  MoveEffect Base Early Forbidden Geometry2 NoHit Layout Inbound Crown Quiet Response Take Check \
  Start Transit Strategy EarlyReply SearchBridge OwnCaptures OwnOpening DFile Screen Local Threats Parries \
  FourMoves Group{0..7} Initial Landings Combined FirstLanding TwinTrapBase TwinTrap RepairBase Repair \
  FifthBase FifthWhite FifthBlack KeysWhite KeysBlack MateWhite MateBlack FifthProof Review; do
  echo "$m"
  lean -j1 -o "$m.olean" "$m.lean" | tee "$m.log"
  if grep -Eq 'sorryAx|declaration uses .sorry.|error:|native_decide|Lean.ofReduceBool' "$m.log"; then exit 1;fi
done
python3 - <<'PY'
from pathlib import Path
import re
sources=["Review"]
logs='\n'.join(Path(n+'.log').read_text() for n in sources)
checks=dict(re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]",logs))
wanted={ns+'.'+n for ns,names in [
 ('BlackFour','four_white_moves region_nine original eleven_bridge exact_landings four_bridge combined keeps_time first_landing'),
 ('OwnCaptures.Twin','live unique pre defeat thresholds no_extension repair turning_point'),
 ('FourCapture.Fifth','fifth final_mate live')] for n in names.split()}
assert wanted <= checks.keys(), wanted-checks.keys()
for n in wanted:
    assert set(re.split(r',\s*',checks[n])) <= {'propext','Classical.choice','Quot.sound'}, n
print(f'OK. {len(wanted)} axiom reports checked.')
PY
