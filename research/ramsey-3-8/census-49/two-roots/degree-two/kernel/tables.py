"""Pack the independent-set test witnesses used by Engine and Walk."""
from pathlib import Path
from pools import pack, books

s = """import Engine

/-! Generated verification data. -/
namespace TwoContacts.Kernel
open RamseyCensus
set_option maxHeartbeats 0
set_option maxRecDepth 100000
"""
for i, b in enumerate(books):
    s += f'def d{i} : Book := ⟨{len(b)}, {pack(b,20)}⟩\n'
    s += f'theorem db{i} : Sound seven[{i}] d{i} := sound_of_test (by decide +kernel)\n'
Path("Tables.lean").write_text(s + 'end TwoContacts.Kernel\n')
