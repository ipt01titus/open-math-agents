#!/bin/sh
# SPDX-License-Identifier: GPL-3.0-or-later
# Pass the Stockfish src directory from the existing verification bundle.
set -eu
src=${1:?usage: sh BuildAudit.sh stockfish-src-directory}
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
case $(uname -s) in
  Darwin) dead=-Wl,-dead_strip ;;
  *)      dead=-Wl,--gc-sections ;;
esac
"${CXX:-c++}" -std=c++20 -O3 -DNDEBUG -DIS_64BIT -DUSE_POPCNT \
  -ffunction-sections -fdata-sections "$dead" -I"$src" \
  "$src/bitboard.cpp" "$src/attacks.cpp" "$src/movegen.cpp" \
  "$src/position.cpp" "$src/tt.cpp" "$here/AuditSeven.cpp" -o "$here/AuditSeven"
