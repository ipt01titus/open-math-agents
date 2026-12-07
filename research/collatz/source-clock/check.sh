#!/bin/sh
set -eu
cd "$(dirname "$0")"
lean_bin=${LEAN_BIN:-lean}
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
export LEAN_PATH="$build"
base=UniversalMeeting.lean
if [ ! -f "$base" ]; then
    base=../index-returns/UniversalMeeting.lean
fi
"$lean_bin" --version
"$lean_bin" -j1 -o "$build/UniversalMeeting.olean" "$base"
for module in IndexWords WindowCount ProgressionGate FirstIndexObstruction SharpSource ParityDeadline BlockAvoidance FixedWindow PointwiseReturn; do
    "$lean_bin" -j1 -o "$build/$module.olean" "$module.lean"
done
python3 replay.py
