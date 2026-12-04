import ChessPawnRoomEndgameSearch
import ChessPawnRoomReachable
namespace ChessPawnRoomControls
open OMA.S_wp_first_move_advantage_in_chess ChessBoundedSearch ChessPrunedSearch ChessPawnRoomEndgameSearch
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

theorem actual_white (n : Nat) : evaluate .white n ChessPawnRoomLine.g55 = true := by
  rw [evaluate_eq _ _ _ ChessPawnRoomReachable.actual_past,solve_eq,
    ChessCompactSearch.search_spec _ _ _ ChessPawnRoomReachable.actual_past]
  exact necessary .white n (ChessPawnRoomReachable.nonloss rfl)
theorem static_white (n : Nat) : evaluate .white n ChessPawnRoomExamples.whiteGame = true := by
  have past : ChessIrreversible.Past ChessPawnRoomExamples.whiteGame := by simp [ChessIrreversible.Past,ChessPawnRoomExamples.whiteGame]
  rw [evaluate_eq _ _ _ past,solve_eq,ChessCompactSearch.search_spec _ _ _ past]
  exact necessary .white n (ChessPawnRoomExamples.full_nonloss 8 1 .white rfl)
theorem static_black (n : Nat) : evaluate .black n ChessPawnRoomExamples.blackGame = true := by
  have past : ChessIrreversible.Past ChessPawnRoomExamples.blackGame := by simp [ChessIrreversible.Past,ChessPawnRoomExamples.blackGame]
  rw [evaluate_eq _ _ _ past,solve_eq,ChessCompactSearch.search_spec _ _ _ past]
  exact necessary .black n (ChessPawnRoomExamples.full_nonloss 8 1 .black rfl)

theorem old_actual_uncertified : ChessReservedEndgameSearch.certificate .white ChessPawnRoomLine.g55 = false := by decide
theorem initial_uncertified (c : Color) : ChessPawnRoomCheck.sparse c initial.pos = false := by cases c <;> decide

def enemyKnight : Position :=
  { ChessPawnRoomLine.p55 with board := Function.update ChessPawnRoomLine.p55.board (1,7) (some ⟨.black,.knight⟩) }
theorem knight_rejected : ChessPawnRoomCheck.sparse .white enemyKnight = false := by decide

theorem rejects_black : evaluate .black 2 ChessSearchControls.start = false := by
  rw [evaluate_eq _ _ _ (by simp [ChessIrreversible.Past,ChessSearchControls.start])]
  exact ChessSearchControls.rejects_black

#print axioms actual_white
#print axioms static_white
#print axioms static_black
#print axioms old_actual_uncertified
#print axioms initial_uncertified
#print axioms knight_rejected
#print axioms rejects_black
end ChessPawnRoomControls
