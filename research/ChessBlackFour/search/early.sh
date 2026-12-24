#!/usr/bin/env bash
# Place alongside coverage.hpp and fortress.cpp.
set -euo pipefail
cd "$(dirname "$0")"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
compiler=${CXX:-g++}
flags=(-std=c++17 -O3 -march=native)
"$compiler" "${flags[@]}" fortress.cpp -o "$work/fortress"
"$work/fortress" > "$work/fortress.log"
diff -u fortress.log "$work/fortress.log"
"$compiler" "${flags[@]}" early.cpp -o "$work/early"
for stage in 1 2 3 4 5; do
  "$work/early" "$stage" | tee -a "$work/early.log"
done
diff -u early.log "$work/early.log"
python3 early.py
