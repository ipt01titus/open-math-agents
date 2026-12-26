#!/usr/bin/env bash
set -euo pipefail
p="$(cd "$(dirname "$0")" && pwd)"
t="$(mktemp -d)"
trap 'rm -rf "$t"' EXIT
cp "$p/../ChessBlackFourteen/lean/Rules.lean" "$p/../ChessBlackFourteen/lean/Decisions.lean" \
   "$p/../ChessBlackFifteen/lean/B7Retreat.lean" "$p/../ChessBlackSixteen/lean/B7Sources.lean" \
   "$p/../ChessBlackSixteen/lean/B7King.lean" "$p"/lean/*.lean "$t/"
cd "$t"
export LEAN_PATH=.
lean --version
for x in Rules Decisions B7Retreat B7Sources B7King EarlyPlan B7WaitGeometry QuietTransfer; do
  echo "Checking $x"
  lean -o "$x.olean" "$x.lean"
done
