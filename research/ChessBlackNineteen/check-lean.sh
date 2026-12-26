#!/usr/bin/env bash
set -euo pipefail
p="$(cd "$(dirname "$0")" && pwd)"
t="$(mktemp -d)"
trap 'rm -rf "$t"' EXIT
cp "$p/../ChessBlackFourteen/lean/Rules.lean" "$p/../ChessBlackFourteen/lean/Decisions.lean" "$p"/lean/*.lean "$t/"
cd "$t"
export LEAN_PATH=.
lean --version
for x in Rules Decisions StaticThreshold Irreversible ForgetHistory StaticEquivalence Bellman Discovered; do
  echo "Checking $x"
  lean -o "$x.olean" "$x.lean"
done
