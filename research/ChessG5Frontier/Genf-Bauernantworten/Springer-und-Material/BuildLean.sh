#!/bin/sh
# Usage: sh BuildLean.sh "$FORMAL" [path to Rochaderecht] [path to Zugfolgen-402]
set -eu
project=$(cd "$1" && pwd)
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
prior=$(cd "${2:-$here/../Rochaderecht}" && pwd)
base=$(cd "${3:-$here/../Zugfolgen-402}" && pwd)
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
export LEAN_PATH="$out"
cd "$project"
build() {
  lake env lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true -R "$1" -o "$out/$2.olean" "$1/$2.lean"
}
build "$prior" Rochaderecht > "$out/base.log"
(
  for m in ClockRows ClockSplit Excursion LiveTour ClockRootTest; do build "$here" "$m"; done
) > "$out/root.log" &
root=$!
(build "$here" MatesSeven && build "$here" MateEight) > "$out/mate.log" &
mate=$!
for m in JoinCheck JoinResult Table;do build "$base" "$m" >>"$out/base.log";done
certificate() {
  n=$1
  build "$here" "$2"
  build "$here" "$3" > "$out/count$n.log" &
  count=$!
  for group in "0 1" "2 3" "4 5" "6 7";do
    pids=""
    for i in $group;do
      build "$here" "Set${n}_$i" &
      pids="$pids $!"
    done
    for pid in $pids;do wait "$pid";done
  done
  wait "$count"
  cat "$out/count$n.log"
  build "$here" "$4"
}
certificate 402 Rev402 Test402 Claim402 > "$out/402.log" &
first=$!
certificate 417 Data417 Count417 Proof417 > "$out/417.log" &
second=$!
for pid in "$root" "$mate" "$first" "$second";do
  if ! wait "$pid";then cat "$out"/*.log >&2;exit 1;fi
done
cat "$out/root.log" "$out/mate.log" "$out/402.log" "$out/417.log" > "$out/axioms.txt"
diff -u "$here/Lean-Pruefung.txt" "$out/axioms.txt"
cat "$out/axioms.txt"
