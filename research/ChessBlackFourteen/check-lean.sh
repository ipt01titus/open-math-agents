#!/usr/bin/env bash
# Lean 4.33.1; no Mathlib dependency.
set -eu
cd "$(dirname "$0")/lean"
export LEAN_PATH=.
for f in Rules Decisions B7Geometry LiveTrace B7Snapshots B7Final B7Live; do
  "${LEAN:-lean}" -o "$f.olean" "$f.lean"
done
