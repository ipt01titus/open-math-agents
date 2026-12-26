#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
t="$(mktemp -d)"
trap 'rm -rf "$t"' EXIT
flags=(-std=c++20 -O3 -DMANY_INTRUDERS -DINJECTIVE_COVER -DNO_LAST_PRUNE
  -IChessBlackNineteen/search -IChessBlackSeventeen/search -IChessBlackFive/search -IChessBlackTwelve/search -IChessBlackThirteen/search)
g++ "${flags[@]}" ChessBlackTwenty/search/pair20.cpp -o "$t/pair"
g++ "${flags[@]}" ChessBlackTwenty/search/adaptive_pair20.cpp -o "$t/adaptive"
g++ "${flags[@]}" ChessBlackNineteen/search/nd8_partition.cpp -o "$t/partition"
for src in 37 42 44; do
  "$t/pair" 38 27 1 "$src" 21 27 2000000 2 27 21 > "$t/Nd5-$src.log"
  tail -1 "$t/Nd5-$src.log"
done
printf '2 -1 27 1\n' | "$t/partition" 47 2 12000000 0
for q in 38 47; do
  "$t/adaptive" "$q" 42 0 -3 0 0 0 2000000 1 8000
done
