#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
sed -e '/^uint64_t perft/,$d' -e '/^struct Board{/i struct Board; inline void recordOpponent(const Board\&);' \
   -e '/template<int mode,class G> bool each.*{/a\  if(mode==0\&\&c==1)recordOpponent(*this);' \
    ../../ChessReset118/census/split.cpp > "$tmp/rules.hpp"
cat move_audit.hpp >> "$tmp/rules.hpp"
for name in early_f2 opening; do
  g++ -Wall -O3 -std=c++17 -I"$tmp" "$name.cpp" -o "$tmp/$name"
  export CHESS_LOG="$tmp/$name.bin"
  "$tmp/$name" opening.txt roots.txt > "$tmp/$name.out"
  echo "$name"
  python3 move_audit.py "$CHESS_LOG"
done
