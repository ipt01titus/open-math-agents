#!/bin/sh
set -eu
project=$(cd "$1" && pwd)
dependencies=$(cd "$2" && pwd)
sources=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
export LEAN_PATH="$out:$dependencies"
cd "$project"
for name in ChessGenevaKnights ChessGenevaPawns ChessGenevaPawnMatesA ChessGenevaPawnMatesB ChessGenevaPawnMatesC ChessGenevaPawnMatesD ChessGenevaPawnFrontier; do
  lake env lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true -R "$sources" -o "$out/$name.olean" "$sources/$name.lean"
done
