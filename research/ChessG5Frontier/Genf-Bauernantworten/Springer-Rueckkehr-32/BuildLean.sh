#!/bin/sh
# Usage: sh BuildLean.sh "$FORMAL" [path to Rochaderecht] [path to Springer-und-Material]
set -eu
project=$(cd "$1" && pwd)
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
prior=$(cd "${2:-$here/../Rochaderecht}" && pwd)
base=$(cd "${3:-$here/../Springer-und-Material}" && pwd)
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
export LEAN_PATH="$out"
cd "$project"
build() {
  lake env lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true -R "$1" -o "$out/$2.olean" "$1/$2.lean"
}
build "$prior" Rochaderecht > "$out/base.log" || { cat "$out/base.log" >&2; exit 1; }
for m in ClockRows ClockSplit Excursion LiveTour ClockRootTest; do
  build "$base" "$m" >> "$out/base.log" || { cat "$out/base.log" >&2; exit 1; }
done
(
  for m in RouteData ReturnPath ReturnClaims ReturnValue Bridge Seven; do build "$here" "$m"; done
) > "$out/route.log" &
route=$!
(
  for m in ReturnRank ReturnPairs ReturnDelete ReturnPivot ReturnResult; do build "$here" "$m"; done
) > "$out/tempo.log" &
tempo=$!
fail=0
for pid in "$route" "$tempo"; do wait "$pid" || fail=1; done
cat "$out/route.log" "$out/tempo.log" > "$out/result.log"
cat "$out/result.log"
if [ "$fail" != 0 ]; then exit 1; fi
if [ -f "$here/Lean-Pruefung.txt" ]; then diff -u "$here/Lean-Pruefung.txt" "$out/result.log"; fi
