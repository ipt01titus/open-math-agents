"""Audit the 27 kernel dependency reports produced by CheckResults.lean."""
from pathlib import Path
import re
import sys
names = set(re.findall(r'^#print axioms (TwoCapture\.\w+)',Path('CheckResults.lean').read_text(),re.M))
assert len(names)==27 and {'TwoCapture.stage_two','TwoCapture.both_sides'} <= names
out = Path(sys.argv[1]).read_text()
reports = dict(re.findall(r"'(TwoCapture\.\w+)' depends on axioms: \[(.*?)\]",out))
assert set(reports)==names, names.symmetric_difference(reports)
for name,deps in reports.items():
    assert set(deps.split(', ')) <= {'propext','Classical.choice','Quot.sound'}, (name,deps)
print(f'All {len(names)} axiom reports passed, including stage_two and both_sides.')
