#!/usr/bin/env bash
# Full replay uses a single process per case. Long cases can take many minutes.
# The --quick mode verifies the transcripts and independently replays the
# concrete openings in python-chess. It does not repeat the C++ proof search.
set -euo pipefail
cd "$(dirname "$0")"
case "${1:-}" in
  ""|--quick) ;;
  *) echo "Usage: bash replay.sh [--quick]" >&2; exit 2 ;;
esac
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
unset PYTHONOPTIMIZE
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
bash late.sh "${1:-}"
bash h5.sh "${1:-}"
bash h4.sh "${1:-}"
bash midrun.sh "${1:-}"
if [[ -z ${1:-} ]]; then
    for s in strike fhold fseven f7 specific gate pre offset exact4 side3 side4 edge3;do
        build "$s" "search/$s.cpp"
    done
    build three ../ChessBlackNine/search/three.cpp
    "$out/three" 4 a7 h7 d6 >"$out/three.log"
    grep '^4 ' ../ChessBlackNine/logs/three.log >"$out/old.log"
    diff -u "$out/old.log" "$out/three.log"
    for t in 17 22; do check gate$t "$out/gate" "$t"; done
    for t in 16 23 24 25 26 30; do check pre$t "$out/pre" "$t"; done
    for t in 27 28 29; do
        check off$t "$out/offset" "$t" 20 9
        for s in 20 9;do check "ex$t-$s" "$out/exact4" "$t" "$s" 1; done
    done
    sides(){
        for t in 17 22 21; do "$out/side4" "$t"; done
    }
    check side4 sides
    earlysides(){
        for t in 17 20 21 22 11; do "$out/side3" "$t"; done
    }
    check side3 earlysides
    edges(){
        "$out/edge3" 16 0 21
        "$out/edge3" 16 21 31
        "$out/edge3" 16 31 32
        "$out/edge3" 23 0 31
        "$out/edge3" 23 31 32
    }
    check edge3 edges
    for t in Q R;do check finalf$t "$out/f7" "$t";done
    for t in 13 21 24 31;do check spec$t "$out/specific" "$t" 1;done
    strikes(){
        for t in Ba7 Bc6 Bc8 Bd6 Bg7 Bh7 Nc6 Nd6 Qa7 Qb7 Qc6 Qc8 Qg7 Qh7;do
            "$out/strike" "$t"
        done
    }
    holds(){
        for t in Bf7 Qf7;do "$out/fhold" "$t";done
    }
    sevens(){
        for t in Bf7 Qf7;do
            "$out/fseven" "$t" 6 2>"$out/$t-prefix.log"
            diff -u "logs/$t-prefix.log" "$out/$t-prefix.log"
        done
    }
    check strike strikes
    check fhold holds
    check qh5 "$out/fseven" Qh5 6
    check fseven sevens
fi
check strikecheck python3 search/strikecheck.py
check countside python3 search/countside.py
check count3 python3 search/count3.py
check total python3 search/total.py
check edgecount python3 search/edgecount.py
check frontier python3 search/frontier.py
check remaining python3 search/frontier.py --uci
