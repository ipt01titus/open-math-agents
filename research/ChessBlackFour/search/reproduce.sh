#!/usr/bin/env bash
# Run with GNU g++ 14, bash and chess 1.11.2 under Python 3.
set -euo pipefail
cd "$(dirname "$0")"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
compiler=${CXX:-g++}
flags=(-std=c++17 -O3 -march=native -pthread)
case "${1:-certificates}" in
  certificates)
    for check in landings fortress; do
      "$compiler" "${flags[@]}" -fsanitize=undefined -fno-sanitize-recover=undefined "$check.cpp" -o "$work/$check"
      "$work/$check" | tee "$work/$check.log"
      diff -u "$check.log" "$work/$check.log"
    done
    python3 validate.py eleven.log
    ;;
  audit)
    "$compiler" "${flags[@]}" -fsanitize=undefined -fno-sanitize-recover=undefined audit.cpp -o "$work/audit"
    cp audit.py "$work/"
    (cd "$work" && python3 audit.py) | tee "$work/audit.log"
    diff -u audit.log "$work/audit.log"
    ;;
  eleven)
    "$compiler" "${flags[@]}" extended.cpp -o "$work/extended"
    "$work/extended" 11 "${CACHE_BITS:-24}" "${WORKERS:-5}" 2>&1 | tee "$work/eleven.log"
    python3 validate.py "$work/eleven.log"
    ;;
  *)
    echo 'Usage: bash reproduce.sh [certificates|audit|eleven]' >&2
    exit 2
    ;;
esac
