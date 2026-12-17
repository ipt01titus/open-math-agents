#!/bin/sh
# Usage: sh BuildLean.sh "$FORMAL" [path to Rochaderecht] [path to Springer-und-Material] [path to Springer-Rueckkehr-32]
set -eu
project=$(cd "$1" && pwd)
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
prior=$(cd "${2:-$here/../../Rochaderecht}" && pwd)
base=$(cd "${3:-$here/../../Springer-und-Material}" && pwd)
old=$(cd "${4:-$here/../../Springer-Rueckkehr-32}" && pwd)
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
export LEAN_PATH="$out"
cd "$project"
build() {
  lake env lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true -R "$1" -o "$out/$2.olean" "$1/$2.lean"
}
prerequisite() {
  build "$1" "$2" > "$out/$2.base" || { cat "$out/$2.base" >&2; exit 1; }
}
prerequisite "$prior" Rochaderecht
for m in ClockRows ClockSplit Excursion LiveTour ClockRootTest MatesSeven; do prerequisite "$base" "$m"; done
(
  for m in RouteData ReturnPath ReturnClaims ReturnValue Bridge Seven; do prerequisite "$old" "$m"; done
  for m in KnightExit KnightCriterion; do build "$here" "$m"; done
) > "$out/route.log" &
route=$!
(
  for m in ReturnRank ReturnPairs ReturnDelete ReturnPivot ReturnResult; do prerequisite "$old" "$m"; done
  for m in DualValue DualBook DualCount DualPatch MirrorFive Rows; do build "$here" "$m"; done
) > "$out/dual.log" &
dual=$!
fail=0
for pid in "$route" "$dual"; do wait "$pid" || fail=1; done
cat "$out/route.log" "$out/dual.log" > "$out/result.log"
if [ "$fail" != 0 ]; then cat "$out/result.log" >&2; exit 1; fi
build "$here" Product >> "$out/result.log" || { cat "$out/result.log" >&2; exit 1; }
build "$here" Threshold >> "$out/result.log" || { cat "$out/result.log" >&2; exit 1; }
cat "$out/result.log"
if [ -f "$here/Lean-Pruefung.txt" ]; then diff -u "$here/Lean-Pruefung.txt" "$out/result.log"; fi
