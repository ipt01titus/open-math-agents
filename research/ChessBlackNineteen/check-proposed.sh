#!/usr/bin/env bash
set -euo pipefail
p="$(cd "$(dirname "$0")" && pwd)"
t="$(mktemp -d)"
trap 'rm -rf "$t"' EXIT
mkdir -p "$t/OMAStatements" "$t/OMAReductions"
sed 's/ChessB7Rules/OMA.S_wp_first_move_advantage_in_chess/g' "$p/../ChessBlackFourteen/lean/Rules.lean" > "$t/OMAStatements/S_wp_first_move_advantage_in_chess.lean"
cat > "$t/OMAReductions/R_wp_first_move_advantage_in_chess_R2.lean" <<'LEAN'
import OMAStatements.S_wp_first_move_advantage_in_chess
namespace OMA.R_wp_first_move_advantage_in_chess_R2
open OMA.S_wp_first_move_advantage_in_chess
def H2 : Prop :=
  ∃ S : Nat → Game → Prop, S 11801 initial ∧
    ∀ n g, S (n+1) g →
      (Checkmate g.pos → g.pos.turn ≠ .black) ∧
      ((∀ o, ¬ Ended g o) →
        if g.pos.turn = .black then CanClaimDraw g ∨ ∃ m, Legal g.pos m ∧ S n (g.next m)
        else ∀ m, Legal g.pos m → S n (g.next m))
end OMA.R_wp_first_move_advantage_in_chess_R2
LEAN
cd "$t"; export LEAN_PATH=.
lean -o OMAStatements/S_wp_first_move_advantage_in_chess.olean OMAStatements/S_wp_first_move_advantage_in_chess.lean
lean -o OMAReductions/R_wp_first_move_advantage_in_chess_R2.olean OMAReductions/R_wp_first_move_advantage_in_chess_R2.lean
cp "$p/reduction/R2.H2.static.lean" Proposed.lean
cp "$p/reduction/wp-first-move-advantage-in-chess.R2.H2.R2.lean" Split.lean
lean Proposed.lean
lean Split.lean
