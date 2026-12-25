#!/usr/bin/env bash
# Run from the ChessBlackTen directory, or from the directory of this script.
# Requires the successful late-position proofs hit.cpp b7, e6 and f6.
set -euo pipefail
cd "$(dirname "$0")"
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
build(){
    local run=$1
    shift
    "${CXX:-g++}" -std=c++17 -O3 -march=native -I ../ChessBlackFive/search -I ../ChessBlackNine/search "$@" -o "$out/$run"
}
check(){
    local log=$1
    shift
    echo "Checking $log"
    "$@" >"$out/$log.log"
    diff -u "logs/$log.log" "$out/$log.log"
}
if [[ ${1:-} != --quick ]];then
    for s in midblock midline midb midpool midinstant;do
        build "$s" "search/$s.cpp"
    done
    build midfast -DMID_FAST search/midblock.cpp
    runblock(){
        "$out/midblock" 3 8 0 4
        "$out/midblock" 3 12 3 4
        "$out/midblock" 3 14 5 5
        "$out/midblock" 3 15 7 5
        "$out/midblock" 3 19 10 4
        "$out/midblock" 4 14 5 5
        "$out/midblock" 4 18 9 5
    }
    runb(){
        "$out/midb" 4
        "$out/midb" 3
    }
    runline(){
        "$out/midline" 3 9 0 4 4 18 4 3 11 0
        "$out/midline" 3 9 0 3 4 31 0 1 9 0
    }
    check midblock runblock
    check midline runline
    check midb runb
    check midf6 "$out/midfast" 4 21 12 5
    check midc6 "$out/midfast" 3 18 9 5
    check midpool "$out/midpool" 4 20 13 5
    runinstant(){
        "$out/midinstant" 0 25
        "$out/midinstant" 25 32
        # The sixteen cases omitted in the upper range use one more
        # concrete ply pair after 5.Qh5+ g6. Normalize the count field.
        "$out/midline" 3 20 13 1 4 31 4 14 22 1 |
            awk '$12==16 && $15=="PASS" {print "5.Qh5+ g6 histories",$12,"nodes",$14,$15}'
    }
    check midinstant runinstant
fi
unset PYTHONOPTIMIZE
check countmid python3 search/countmid.py
