"""Check the exact set of Lean axiom reports, rejecting omissions and duplicates."""
from pathlib import Path
import re
import sys

allowed = {"propext", "Classical.choice", "Quot.sound"}
expected = re.findall(r"^#print axioms ([\w.]+)$", Path("CheckResults.lean").read_text(), re.M)
if len(expected) != 40 or len(set(expected)) != len(expected):
    raise SystemExit("Unexpected or duplicate theorem names in CheckResults.lean")

log = Path(sys.argv[1]).read_text()
if re.search(r"error:|sorryAx|declaration uses .sorry.", log):
    raise SystemExit("Errors or proof gaps in the audit output")
reports = re.findall(r"'([\w.]+)' depends on axioms:\s*\[([^]]*)\]", log)
names = [name for name, _ in reports]
if sorted(names) != sorted(expected):
    raise SystemExit(f"Unexpected axiom reports or duplicates: {set(names) ^ set(expected)}")
for name, axioms in reports:
    extra = {entry.strip() for entry in axioms.split(",")} - allowed
    if extra:
        raise SystemExit(f"{name} uses additional axioms: {extra}")
print(f"All {len(expected)} axiom reports passed.")
