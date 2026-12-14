#!/bin/sh
set -eu
project=$(cd "$1" && pwd)
dependencies=$(cd "$2" && pwd)
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
prior=$(cd "$here/.." && pwd)
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
export LEAN_PATH="$out:$dependencies"
cd "$project"
build() {
  dir=$1
  shift
  for name in "$@"; do
    lake env lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true -R "$dir" -o "$out/$name.olean" "$dir/$name.lean"
  done
}
build "$prior" ChessGenevaKnights ChessGenevaPawns ChessGenevaPawnMatesA ChessGenevaPawnMatesB ChessGenevaPawnMatesC ChessGenevaPawnMatesD ChessGenevaPawnFrontier
build "$prior/Vierter-Zug" ChessGenevaMaterial ChessGenevaFourthC
build "$prior/Dritter-Zug" ChessGenevaCover ChessGenevaTransfer
build "$here" ChessTradeRights ChessTradeRows ChessTradeSix0 ChessTradeSix1 ChessTradeSix2 ChessTradeBridge ChessTradeWhite ChessTradeResult ChessTradeBoth ChessTradeHistory ChessTradeBarrier ChessTradeBarrier60 ChessTradeBarrier61 ChessTradeBarrier62 ChessTradeSharp ChessTradeOutcome
