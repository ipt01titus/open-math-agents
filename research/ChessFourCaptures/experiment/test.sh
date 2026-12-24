#!/usr/bin/env bash
# Full external proof. Terminate on any failed assertion or witness mismatch.
set -euo pipefail
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
sed '/^uint64_t perft/,$d' ../../ChessReset118/census/split.cpp > "$tmp/rules.hpp"
for name in early_f2 opening check5; do
  g++ -Wall -O3 -std=c++17 -I"$tmp" "$name.cpp" -o "$tmp/$name"
done
"$tmp/early_f2" > "$tmp/f2"
python3 early_f2.py "$tmp/f2"
python3 - "$tmp/f2" <<'PY'
import sys
from pathlib import Path
assertions = set(Path(sys.argv[1]).read_text().splitlines())
if len(assertions) != 21 or not assertions <= set(Path("roots.txt").read_text().splitlines()):
    raise ValueError("unverified f2 root")
PY
"$tmp/opening" opening.txt roots.txt
python3 examples.py
"$tmp/check5" local.txt roots.txt
if [[ "${1:-}" == --rebuild ]]; then
  g++ -std=c++17 -O3 emit5.cpp -o "$tmp/emit"
  "$tmp/emit" roots.txt > "$tmp/regen"
  cmp local.txt "$tmp/regen"
  echo "Regenerated the full certificate byte for byte."
fi
