"""Validate all dependency reports in CheckResults.lean."""
from pathlib import Path
import re
import sys
if not __debug__:
    raise RuntimeError("Enable assertion checking")
names = set(re.findall(r'^#print axioms ([\w.]+)',Path('CheckResults.lean').read_text(),re.M))
assert len(names)==26
out = Path(sys.argv[1]).read_text()
reports = dict(re.findall(r"'([\w.]+)' depends on axioms:\s*\[([^]]*)\]",out))
assert set(reports)==names, names.symmetric_difference(reports)
for name,deps in reports.items():
    assert set(s.strip() for s in deps.split(',')) <= {'propext','Classical.choice','Quot.sound'}, (name,deps)
print(f'All {len(names)} axiom reports passed.')
