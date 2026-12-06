#!/bin/sh
set -eu
cd "$(dirname "$0")"
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
export LEAN_PATH="$build"
lean_bin=${LEAN_BIN:-lean}
"$lean_bin" --version
for module in UniversalMeeting WordOffsets Separation ClockTree InternalClock IndexReturns RefinedFamilies; do
    "$lean_bin" -j1 -o "$build/$module.olean" "$module.lean"
done
python3 verify_returns.py
