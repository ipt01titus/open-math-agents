#!/usr/bin/env bash
# Replays the actual C++ proof searches (not a Lean verification of C++).
# Optional modes: family, chain, bounded, exact, targets, all. Default all.
set -euo pipefail
cd "$(dirname "$0")/.."
P=ChessBlackTwentyOne
t="$(mktemp -d)"
trap 'rm -rf "$t"' EXIT
mode=${1:-all}
flags=(-std=c++20 -O3 -DMANY_INTRUDERS -DINJECTIVE_COVER -DNO_LAST_PRUNE
  -IChessBlackNineteen/search -IChessBlackSeventeen/search -IChessBlackFive/search -IChessBlackTwelve/search -IChessBlackThirteen/search)
if [[ "$mode" == family || "$mode" == all ]]; then
 g++ "${flags[@]}" "$P/search/family21.cpp" -o "$t/family"
 for q in 38 47; do
  for s in '7 6' '11 2'; do
    read f u <<<"$s"
    "$t/family" "$q" 10 18 "$f" "$u" 1000000 1 12000 >"$t/pair-$q-$f-$u.log"
    grep '^result PASS' "$t/pair-$q-$f-$u.log"
  done
 done
fi
if [[ "$mode" == chain || "$mode" == all ]]; then
 g++ "${flags[@]}" "$P/search/chain_batch21.cpp" -o "$t/chain"
 for i in 0 1 2 3; do
    "$t/chain" 1000000 1 <"$P/experiments/chain$i.txt" >"$t/chain$i.log"
    test "$(grep -c '^result .* PASS' "$t/chain$i.log")" = "$(wc -l <"$P/experiments/chain$i.txt")"
    grep '^result' "$t/chain$i.log"
 done
 printf '%s\n' -1 | "$t/chain" 1000000 1 >"$t/relaxed.log"
 grep '^result -1 PASS' "$t/relaxed.log"
 g++ "${flags[@]}" "$P/search/rooks21.cpp" -o "$t/rooks"
 "$t/rooks" 1000000 1 <"$P/experiments/rook-positions.txt" >"$t/rooks.log"
 test "$(grep -c '^result .* PASS' "$t/rooks.log")" = 9
 grep '^result' "$t/rooks.log"
fi
if [[ "$mode" == bounded || "$mode" == all ]]; then
 g++ "${flags[@]}" "$P/search/bounded21.cpp" -o "$t/bounded"
 for w in 0 1; do
  if [[ "$w" == 0 ]]; then e=100000; cap=4000000; else e=200000; cap=10000000; fi
  while read q i j ww f u; do
   "$t/bounded" "$q" "$i" "$j" "$w" "$e" "$cap" "$f" "$u" | grep '^result .* PASS'
  done <"$P/experiments/bounded$w.txt"
 done
fi
if [[ "$mode" == exact || "$mode" == all ]]; then
 for variant in normal nodom; do
  opts=()
  if [[ "$variant" == nodom ]]; then opts=(-DNO_DOMINANCE); fi
  g++ -std=c++17 -O3 "${opts[@]}" -IChessBlackFive/search "$P/search/exact21.cpp" -o "$t/exact"
  "$t/exact" 25000000 2 <"$P/experiments/retry48.txt" >"$t/$variant.log"
  test "$(grep -c ' SAFE ' "$t/$variant.log")" = 48
  echo "$variant: 48/48 SAFE"
 done
fi
if [[ "$mode" == targets || "$mode" == all ]]; then
 g++ -std=c++17 -O3 -IChessBlackFive/search "$P/search/exact21.cpp" -o "$t/exact"
 for w in 0 1; do
  "$t/exact" 25000000 "$w" <"$P/logs/targets/input.txt" >"$t/target$w.log"
  diff <(cut -d' ' -f1-7 "$P/logs/targets/w$w.log") <(cut -d' ' -f1-7 "$t/target$w.log")
 done
 python "$P/experiments/target_witnesses.py"
 python "$P/experiments/prepare_adaptive.py" "$t/adaptive"
 for i in 0 1 2; do
  "$t/exact" 25000000 1 <"$t/adaptive/in$i" >"$t/adaptive/in$i.log"
  test "$(grep -c ' SAFE ' "$t/adaptive/in$i.log")" = "$(wc -l <"$t/adaptive/in$i")"
 done
 echo '66/66 adaptive replies SAFE'
fi
