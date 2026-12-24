"""Check the exact upstream file and the scope of the local import substitution."""
from pathlib import Path
import hashlib
root=Path(__file__).parent
raw=(root/'upstream/wp-first-move-advantage-in-chess.lean').read_bytes()
assert hashlib.sha1(f'blob {len(raw)}\0'.encode()+raw).hexdigest()=='de1e1d32a3cd4c40385046577274dd07da4fc267'
trim=(root/'lean/OMAStatements/S_wp_first_move_advantage_in_chess.lean').read_bytes()
for src in [raw,trim]:
    hdr=src.split(b'/-!',1)[0].strip().splitlines()
    assert all(x.startswith(b'import Mathlib') for x in hdr)
assert raw.split(b'/-!',1)[1].rstrip()==trim.split(b'/-!',1)[1].rstrip()
print('Upstream blob and Lean definitions match. Only imports and trailing whitespace differ.')
