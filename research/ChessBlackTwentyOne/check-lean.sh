#!/usr/bin/env bash
set -euo pipefail
p="$(cd "$(dirname "$0")" && pwd)"
t="$(mktemp -d)"
trap 'rm -rf "$t"' EXIT
cp "$p/../ChessBlackFourteen/lean/Rules.lean" "$p/../ChessBlackFourteen/lean/Decisions.lean" "$p/../ChessBlackNineteen/lean/"*.lean "$p/../ChessBlackTwenty/lean/"*.lean "$p/lean/"*.lean "$t/"
cd "$t"; export LEAN_PATH=.
lean --version
for x in Rules Decisions StaticThreshold Irreversible ForgetHistory StaticEquivalence Bellman Segments PairClosure Stationary Reachability LandingBudget Handoffs; do
  echo "Checking $x"
  lean -o "$x.olean" "$x.lean"
done
