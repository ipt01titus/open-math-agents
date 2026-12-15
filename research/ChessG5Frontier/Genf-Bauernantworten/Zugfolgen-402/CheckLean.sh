#!/bin/sh
set -eu
project=$(cd "$1" && pwd)
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
prior=$(cd "${2:-$here/../Rochaderecht}" && pwd)
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
export LEAN_PATH="$out"
cd "$project"
build() {
  lake env lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true -R "$1" -o "$out/$2.olean" "$1/$2.lean"
}
build "$prior" Rochaderecht
for name in JoinCheck JoinResult Table Data402; do
  build "$here" "$name"
done
for group in "0 1 2" "3 4 5" "6 7"; do
  group_pids=""
  for i in $group; do
    build "$here" "Batch$i" &
    group_pids="$group_pids $!"
  done
  for pid in $group_pids; do wait "$pid"; done
done
for name in Count402 Proof402 Pinpoint; do
  build "$here" "$name"
done
