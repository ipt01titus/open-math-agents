#!/usr/bin/env bash
# Requires Lean 4.33.1 and Python with python-chess.
set -euo pipefail
p="$(cd "$(dirname "$0")" && pwd)"; t="$(mktemp -d)"
trap 'rm -rf "$t"' EXIT
cp "$p/../ChessBlackFourteen/lean/Rules.lean" "$p/../ChessBlackFourteen/lean/Decisions.lean" \
   "$p/../ChessBlackNineteen/lean/"*.lean "$p/../ChessBlackTwenty/lean/"*.lean \
   "$p/../ChessBlackTwentyOne/lean/"*.lean "$p/../ChessBlackTwentyTwo/lean/"*.lean "$p/lean/"*.lean "$t/"
cd "$t"; export LEAN_PATH=.
lean --version
for x in Rules Decisions StaticThreshold Irreversible ForgetHistory StaticEquivalence Bellman Segments PairClosure Stationary Reachability LandingBudget Handoffs ExactMoves FiniteChecker MateChecker WhiteAttack ClosedGraphs ConcreteEquivalence FiniteCertificates CertificateIO TradeMate UnlimitedCertificates ClockCertificates; do
 echo "Checking $x"
 lean -o "$x.olean" "$x.lean"
done
lean --run ReplayPositive.lean "$p/logs/PositiveCertificate.txt"
python "$p/experiments/generate_lean_traces.py" "$t" "$p/logs"
seq 0 9 | xargs -P "${JOBS:-4}" -I{} sh -c 'lean "TradeTraces$1.lean"' _ {}
