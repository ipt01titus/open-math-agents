#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
(python3 -B regression.py && python3 -B local.py) | diff -u results.txt -
python3 -B third.py | diff -u third.pgn -
echo "All chess checks reproduced."
