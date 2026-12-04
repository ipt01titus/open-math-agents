import ChessStrategicDrawSearch
import ChessControlledWallExamples

namespace ChessStrategicControls
open OMA.S_wp_first_move_advantage_in_chess ChessBoundedSearch ChessPrunedSearch ChessStrategicDrawSearch
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

private theorem past_trace {g h : Game} {n : Nat} (trace : ChessRookCounter.Played g n h) :
    ChessIrreversible.Past g → ChessIrreversible.Past h := by
  induction trace with
  | stop => exact id
  | move _ _ hm _ ih => exact fun hp => ih (ChessIrreversible.past_next hp hm)

theorem exact_past : ChessIrreversible.Past ChessRookCounter.g57 :=
  past_trace ChessRookCounter.actual_play ChessIrreversible.initial_past

/-- The state with 24 units is certified at every horizon, including the full
rule-derived bound. This uses the recorded history of the actual game. -/
theorem accepts_all (c : Color) (n : Nat) : evaluate c n ChessRookCounter.g57 = true := by
  rw [evaluate_eq _ _ _ exact_past, solve_eq, ChessCompactSearch.search_spec _ _ _ exact_past]
  apply necessary c n
  cases c
  · exact ChessControlledWall.nonloss ChessControlledWallExamples.white_region
  · exact ChessControlledWall.nonloss ChessControlledWallExamples.black_region

/-- The same executable rejects the existing forced mate against Black. -/
theorem rejects_black : evaluate .black 2 ChessSearchControls.start = false := by
  rw [evaluate_eq _ _ _ (by simp [ChessIrreversible.Past,ChessSearchControls.start])]
  exact ChessSearchControls.rejects_black

#print axioms accepts_all
#print axioms rejects_black
end ChessStrategicControls
