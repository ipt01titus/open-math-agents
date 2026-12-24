#!/usr/bin/env bash
# Pass the absolute path to the ChessBlackFive directory.
set -euo pipefail
base=$(cd "$1" && pwd)
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
for source in turnfive rankproof extra; do
    g++ -O3 -march=native -std=c++17 "$base/optional/$source.cpp" -o "$tmp/$source"
    "$tmp/$source"
done
g++ -O3 -march=native -std=c++17 -I"$base/search" early.cpp -o "$tmp/early"
for turn in 3 4 5; do
    for batch in 1 2 3 4 5 6 7; do
        case "$turn-$batch" in
            3-7|4-7|5-3) continue ;;
        esac
        "$tmp/early" "$turn" "$batch"
    done
done | tee "$tmp/early.log"
diff -u early.log "$tmp/early.log"
python3 count_early.py "$tmp/early.log"

