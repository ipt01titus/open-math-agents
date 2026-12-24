#!/usr/bin/env bash
# Rebuild from source and keep the recorded logs untouched.
set -euo pipefail
cd "$(dirname "$0")"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
compiler=${CXX:-g++}
flags=(-std=c++17 -O3 -march=native -pthread)
case "${1:-ten}" in
  ten)
    "$compiler" "${flags[@]}" actual.cpp -o "$work/actual"
    "$work/actual" 10 24 6
    ;;
  quick)
    "$compiler" "${flags[@]}" -DPLAIN actual.cpp -o "$work/plain"
    "$work/plain" 7 19 3
    "$compiler" "${flags[@]}" actual.cpp -o "$work/actual"
    "$work/actual" 9 22 4
    ;;
  audit)
    "$compiler" "${flags[@]}" -fsanitize=undefined -fno-sanitize-recover=undefined audit.cpp -o "$work/audit"
    cp audit.py "$work/"
    (cd "$work" && python3 audit.py) | tee "$work/output"
    diff audit.log "$work/output"
    ;;
  *)
    echo 'Usage: bash reproduce.sh [ten|quick|audit]' >&2
    exit 2
    ;;
esac
