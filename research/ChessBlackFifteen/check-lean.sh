#!/usr/bin/env bash
set -euo pipefail
p="$(cd "$(dirname "$0")" && pwd)"
t="$(mktemp -d)"
trap 'rm -rf "$t"' EXIT
cp "$p/../ChessBlackFourteen/lean/Rules.lean" "$p/../ChessBlackFourteen/lean/Decisions.lean" "$p/lean/B7Retreat.lean" "$t/"
cd "$t"
export LEAN_PATH=.
lean --version
lean -o Rules.olean Rules.lean
lean -o Decisions.olean Decisions.lean
lean -o B7Retreat.olean B7Retreat.lean
