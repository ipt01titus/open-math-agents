#!/usr/bin/env bash
# Run from formal-conjectures at 9097e2f90e66d2f6244209cb1c07f7120d17ec53
# under lake env. The working copy of the research sources stays unchanged.
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
scratch=$(mktemp -d "${TMPDIR:-/tmp}/nand-audit.XXXXXXXX")
printf 'Checking in %s\n' "$scratch"
modules=(PNPNandCollisionErrors PNPNandAbelian PNPNandOrderedProducts
         PNPNandFreeOrder PNPNandResets PNPNandResetBounds PNPNandGrouped
         PNPNandSynthesis PNPNandAxis PNPNandErasure PNPNandSparse
         PNPNandShift PNPNandShiftErrors PNPNandShiftLearn PNPNandShiftPayload
         PNPNandShiftNested PNPNandShiftGuard PNPNandShiftRange PNPNandShiftPair)
for f in "${modules[@]}" PNPNandAudit PNPNandSparseAudit PNPNandShiftAudit PNPNandShiftFinalAudit; do
    cp "$src/$f.lean" "$scratch/"
done
cd "$scratch"
export LEAN_PATH=".:$LEAN_PATH"
lean --version
for f in "${modules[@]}"; do
    printf 'Compiling %s\n' "$f"
    lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true -o "$f.olean" "$f.lean"
    leanchecker -v "$f"
done
for f in PNPNandAudit PNPNandSparseAudit PNPNandShiftAudit PNPNandShiftFinalAudit; do
    lean -DwarningAsError=true "$f.lean" | tee -a axioms.log
done
python3 -B - <<'PY'
import re
from pathlib import Path
wanted = [x.split()[-1] for f in ['PNPNandAudit.lean', 'PNPNandSparseAudit.lean', 'PNPNandShiftAudit.lean', 'PNPNandShiftFinalAudit.lean']
          for x in Path(f).read_text().splitlines()
          if x.startswith('#print axioms ')]
seen = {}
for name, deps in re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", Path("axioms.log").read_text()):
    extra = {d.strip() for d in deps.split(',')} - {'propext', 'Classical.choice', 'Quot.sound'}
    if extra:
        raise SystemExit(f"Unexpected dependencies for {name} {extra}")
    seen[name] = deps
if set(seen) != set(wanted) or not wanted:
    raise SystemExit(f"Unexpected audit output {set(wanted) ^ set(seen)}")
print(f'Checked {len(seen)} distinct declarations')
PY
python3 -B "$src/check_nand_resets.py"
python3 -B "$src/check_nand_axis.py"
python3 -B "$src/check_nand_sparse.py"
python3 -B "$src/check_nand_shift.py"
