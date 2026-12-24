#!/usr/bin/env bash
# Run in this directory with g++ and Python 3 (chess 1.11.2).
set -euo pipefail
unset NO_TT ALLOW_FINAL_MATE SIDE
g++ -std=c++17 -O3 -march=native split.cpp -o split
./split |tee perft-new.log
diff perft.log perft-new.log
python3 crosscheck.py |tee moves-new.log
python3 boundary.py
python3 independent.py |tee independent-new.log
SIDE=0 ./split 10 10 |tee white-new.log
grep -q '^10 white 1 ' white-new.log
xargs -P "${JOBS:-5}" -n1 ./split 10 10 <first.txt |tee black-new.log
python3 check_slicing.py black-new.log
