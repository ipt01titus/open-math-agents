#!/usr/bin/env bash
# Pass the path to the folder containing reserves.hpp and its headers.
set -euo pipefail
headers=$(cd "$1" && pwd)
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
g++ -O3 -march=native -std=c++17 -I"$headers" -I"../../ChessBlackFive/search" captures.cpp -o "$tmp/captures"
for route in '3 2' '3 8' '3 9' '3 13' '3 14' '3 18' \
             '4 8' '4 9' '4 12' '4 13' '4 14' '4 18' '4 20' \
             '5 8' '5 9' '5 14' '5 18' '5 20' '5 21'; do
    read -r turn target <<<"$route"
    "$tmp/captures" "$turn" "$target"
done | tee "$tmp/captures.log"
diff -u captures.log "$tmp/captures.log"
python3 count_captures.py "$tmp/captures.log"

