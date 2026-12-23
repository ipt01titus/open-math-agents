"""python3 verify.py /path/to/extracted/archive"""
import sys,hashlib
from pathlib import Path
base=Path(sys.argv[1])
rows=Path(__file__).with_name('Pruefsummen.tsv').read_text().splitlines()[1:]
for row in rows:
    digest,name=row.split('\t')
    if hashlib.sha256((base/name).read_bytes()).hexdigest()!=digest:
        raise ValueError(name)
print(len(rows),'files OK')
