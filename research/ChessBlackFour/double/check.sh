#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
base=${BASE:-../../ChessFourCaptures/experiment}
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
g++ -std=c++17 -O3 -I"$base" check.cpp -o "$tmp/check"
g++ -std=c++17 -O3 -I"$base" emit.cpp -o "$tmp/emit"
for n in 16 16b 18 20; do
    case "$n" in
        16*) table=table16.txt ;;
        *)   table=table20.txt ;;
    esac
    echo "Plan $n, $table"
    "$tmp/check" "$table" "plan$n.txt"
    "$tmp/emit" "plan$n.txt" > "$tmp/table"
    cmp "$table" "$tmp/table"
done
python3 examples.py > "$tmp/examples"
python3 obstruction.py "$base" > "$tmp/c2"
cmp examples.pgn "$tmp/examples"
cmp c2.pgn "$tmp/c2"
echo "Reproduced both tables and all sixteen PGN examples."
