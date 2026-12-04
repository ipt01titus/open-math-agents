import ChessDrawSearch
import ChessBishopLine

namespace ChessRootBridge
open OMA.S_wp_first_move_advantage_in_chess ChessBoundedSearch ChessBareKing

/-- If the bare side can immediately move to an exact draw, neither side can
force a win in the current game. This also applies before a capturable last
pawn is removed from a king-and-bishop endgame. -/
theorem bilateral {g : Game} {c : Color} {m : Move}
    (bare : Bare c g.pos.board) (safe : LastSafe g.pos)
    (turn : g.pos.turn = c) (hm : Legal g.pos m) (d : Dead (play g.pos m)) :
    Guarantees c (nonloss c) g ∧ Guarantees c.other (nonloss c.other) g := by
  constructor
  · exact ChessDrawSearch.draw_nonloss
      (ChessBishopRetro.own_predecessor turn hm (ChessBishopRetro.dead_draw _ d))
  · have eq : c.other.other = c := by cases c <;> rfl
    exact full_nonloss c.other g (by rw [eq]; exact bare) safe

set_option maxRecDepth 8192
set_option maxHeartbeats 3200000

/-- In the actual 59-ply line, the *live* position after 58 plies has the same
two non-loss guarantees as the conjecture requires at the initial position. -/
theorem live_endgame_value (g : Game) (eq : g.pos = ChessBishopLine.p58) :
    Guarantees .white (fun o => o ≠ .blackWins) g ∧
    Guarantees .black (fun o => o ≠ .whiteWins) g := by
  have bare : Bare .white g.pos.board := by
    apply (bareTest_spec _ _).mp
    rw [eq]; decide
  have safe : LastSafe g.pos := by
    rw [eq]; change ¬ InCheck ChessBishopLine.p58.board .black; decide
  exact ⟨ChessDrawSearch.draw_nonloss (ChessBishopLine.last_capture_forces_draw g eq),
    full_nonloss .black g bare safe⟩

#print axioms bilateral
#print axioms live_endgame_value
end ChessRootBridge
