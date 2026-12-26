#!/usr/bin/env bash
set -euo pipefail
p="$(cd "$(dirname "$0")" && pwd)"
t="$(mktemp -d)"
trap 'rm -rf "$t"' EXIT
cp "$p/../ChessBlackFourteen/lean/Rules.lean" "$p/../ChessBlackFourteen/lean/Decisions.lean" \
   "$p/../ChessBlackFifteen/lean/"*.lean "$p/../ChessBlackSixteen/lean/"*.lean \
   "$p/../ChessBlackSeventeen/lean/"*.lean "$p/../ChessBlackEighteen/lean/"*.lean \
   "$p/../ChessBlackNineteen/lean/"*.lean "$p/../ChessBlackTwenty/lean/"*.lean \
   "$p/../ChessBlackTwentyOne/lean/"*.lean "$p/lean/"*.lean "$p/lean/samples/"*.lean "$t/"
cd "$t"; export LEAN_PATH=.
lean --version
for x in Rules Decisions StaticThreshold Irreversible ForgetHistory StaticEquivalence Bellman Segments PairClosure Stationary Reachability LandingBudget Handoffs B7Retreat B7Sources Observations B7King EarlyPlan B7WaitGeometry LowerSources StackMate ExactMoves FiniteChecker MateChecker WhiteAttack ClosedGraphs ConcreteEquivalence StackRefute GraphExamples; do
  echo "Checking $x"
  lean -o "$x.olean" "$x.lean"
done
# Independent samples; these use only the formal chess rules. StackSamples
# are kernel proofs, MateSamples and Qc8Samples are computational replays.
jobs="${JOBS:-6}"
printf '%s\n' MateSamples{0..5} StackSamples{0..5} Qc8Samples{0..1} |
  xargs -P "$jobs" -I{} bash -c 'echo "Checking $1"; lean "$1.lean"' _ {}
