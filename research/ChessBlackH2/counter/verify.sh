#!/usr/bin/env bash
# Run in Bash with GNU g++ and standard Unix utilities.
set -euo pipefail
cd "$(dirname "$0")"
source_cpp="${CENSUS:-../../ChessReset118/census/split.cpp}"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
sed '/^uint64_t perft/,$d' "$source_cpp" > "$tmp/rules.hpp"
cp verify.cpp "$tmp/"
g++ -std=c++17 -O3 -march=native "$tmp/verify.cpp" -o "$tmp/verify"
export LC_ALL=C
"$tmp/verify" > "$tmp/openings"
xargs -n1 -P "${JOBS:-3}" "$tmp/verify" < "$tmp/openings" | sort | tee "$tmp/results"
diff -u results.log "$tmp/results"
