#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
sed '/^uint64_t perft/,$d' ../../ChessReset118/census/split.cpp > "$tmp/rules.hpp"
g++ -std=c++17 -O3 -Wall -I"$tmp" crosscheck.cpp -o "$tmp/replay"
python3 - <<'PY' | "$tmp/replay"
import json
for b in json.load(open("roots.json")):
    print("root",b)
for b,answers in json.load(open("opening.json")).items():
    for t,plan in answers.items():
        print(b,t,plan)
PY
