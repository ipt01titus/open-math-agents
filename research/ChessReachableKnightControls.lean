import ChessKnightReachable
import ChessKnightEndgameSearch
namespace ChessReachableKnightControls
open OMA.S_wp_first_move_advantage_in_chess ChessBoundedSearch ChessPrunedSearch ChessKnightEndgameSearch
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

private theorem past_trace {g h : Game} {n : Nat} (trace : ChessKnightLine.Played g n h) :
    ChessIrreversible.Past g → ChessIrreversible.Past h := by
  induction trace with
  | stop => exact id
  | move _ _ hm _ ih => exact fun hp => ih (ChessIrreversible.past_next hp hm)

theorem exact_past : ChessIrreversible.Past ChessKnightLine.g116 :=
  past_trace ChessKnightLine.actual_play ChessIrreversible.initial_past

theorem accepts_all (n : Nat) : evaluate .white n ChessKnightLine.g116 = true := by
  rw [evaluate_eq _ _ _ exact_past, solve_eq, ChessCompactSearch.search_spec _ _ _ exact_past]
  apply necessary .white n
  exact ChessDrawSearch.draw_nonloss (ChessKnightLine.white_draw rfl)

#print axioms accepts_all
end ChessReachableKnightControls
