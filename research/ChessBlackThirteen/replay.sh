#!/usr/bin/env bash
# Run from the research directory in the same repository.
# The same finite frontier and all positive witness conditions must
# pass the independent audit. Some intermediate tables intentionally
# contain OPEN entries that are closed by another table.
set -euo pipefail
cd "$(dirname "$0")/.."
P=ChessBlackThirteen
run_dir="${RUN_DIR:-$(mktemp -d)}"
mkdir -p "$run_dir"
run_dir="$(cd "$run_dir" && pwd)"
incs=(-IChessBlackTwelve/search -IChessBlackEleven/search -IChessBlackTen/search -IChessBlackNine/search -IChessBlackFive/search)
build(){ local bin="$1" src="$2";shift 2; "${CXX:-g++}" -std=c++17 -O3 "${incs[@]}" "$@" "$P/search/$src.cpp" -o "$run_dir/$bin"; }
run(){ local file="$1" bin="$2" rc=0;shift 2; "$run_dir/$bin" "$@" >"$run_dir/$file" 2>"$run_dir/$file.err" || rc=$?; [[ $rc -le 1 ]]; }
"${LEAN:-lean}" "$P/lean/Adaptive.lean" >"$run_dir/adaptive.log"
build bridge bridge_e6
build second second_watch
build secondT second_watch -DTIGHT_WATCH
build third after_third
build pair third_pair
build pairT third_pair -DTIGHT_WATCH
build diag second_diag
build switch switch_gaps -DTIGHT_WATCH
build trade return_trade
build b8 third_b8 -DTIGHT_WATCH
build earlyc6 early_c6
build earlya7 early_a7
build earlye6 early_e6
for p in 0 1;do run bridge-$p.log bridge "$p";done
for k in 1 2;do run third2-0-$k.log third 0 "$k" -1 32 64 2 5000000;done
for b in 32 47;do run pair-38-$b.log pair 0 38 "$b" 2 5000000;done
for b in 32 38 47;do run pairT-36-$b.log pairT 0 36 "$b" 3 10000000;done
run sw-18-9-0-1-18-2.log second 18 9 0 1 18 2 4 -1 32 64 1 3 6000000
run sw-18-9-1-1-1-3.log second 18 9 1 1 1 3 4 -1 32 64 1 3 6000000
run sw-8-18-0-3-10-3.log second 8 18 0 3 10 3 4 -1 32 64 1 3 6000000
run swT-8-18-0-2-10-3.log secondT 8 18 0 2 10 3 4 -1 32 64 2 3 8000000
for p in 0 1;do for k in 2 3;do
 run swT-8-18-$p-$k-11-2.log secondT 8 18 "$p" "$k" 11 2 4 -1 32 64 2 3 8000000
done;done
for q in 37 45 53 61;do
 run a7q-$q.log secondT 8 18 1 2 11 2 4 -1 "$q" "$((q+1))" 3 3 8000000
 run a7r0q-$q.log secondT 8 18 0 3 11 2 4 -1 "$q" "$((q+1))" 3 3 8000000
 run a7b0q-$q.log secondT 8 18 0 2 11 2 4 -1 "$q" "$((q+1))" 3 3 8000000
done
run diag2-0.log diag 0 10000000
run diag2-1.log diag 1 10000000
run switch-22-2-4--1.log switch 22 2 4 -1 32 64 1 8000000
for q in 34 41 44 47 48 52 60;do
 run h5-$q.log switch 31 2 4 -1 "$q" "$((q+1))" 2 6000000
done
for q in 36 38;do run tradeQtrace-$q.log trade 1 "$q" 2 8000000 1;done
run b8third-Q2.log b8 4 32 64 2 8000000
for q in 33 41 49 57;do run b8Q-$q.log b8 4 "$q" "$((q+1))" 3 8000000;done
for f in "$P/logs"/early*.log;do
 [[ "$(tail -1 "$f")" == result*PASS ]] || continue
 read -r tag turn t i k n <"$f"
 b="$(basename "$f")"
 d=1; if [[ "$t" == 18 && "$k" == 1 ]]; then d=2; fi
 run "$b" "${b%%-*}" "$turn" "$t" "$i" "$k" "$d"
done
CHESS_LOGS="$run_dir" python3 "$P/audit.py" | tee "$run_dir/audit.log"
echo "Reproduced logs: $run_dir"
