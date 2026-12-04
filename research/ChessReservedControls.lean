import ChessReservedEndgameSearch
import ChessReservedReachable
namespace ChessReservedControls
open OMA.S_wp_first_move_advantage_in_chess ChessBoundedSearch ChessPrunedSearch ChessReservedEndgameSearch
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

def whiteGame : Game := ⟨ChessReservedExamples.position .white,0,[]⟩
def blackGame : Game := ⟨ChessReservedExamples.position .black,0,[]⟩

theorem accepts_white (n : Nat) : evaluate .white n whiteGame = true := by
  have past : ChessIrreversible.Past whiteGame := by simp [ChessIrreversible.Past,whiteGame]
  rw [evaluate_eq _ _ _ past, solve_eq, ChessCompactSearch.search_spec _ _ _ past]
  apply necessary .white n
  exact ChessDrawSearch.draw_nonloss (ChessReservedExamples.white_draw rfl)
theorem accepts_black (n : Nat) : evaluate .black n blackGame = true := by
  have past : ChessIrreversible.Past blackGame := by simp [ChessIrreversible.Past,blackGame]
  rw [evaluate_eq _ _ _ past, solve_eq, ChessCompactSearch.search_spec _ _ _ past]
  apply necessary .black n
  exact ChessDrawSearch.draw_nonloss (ChessReservedExamples.black_draw rfl)

theorem actual_white (n : Nat) : evaluate .white n ChessReserveLine.g47 = true := by
  rw [evaluate_eq _ _ _ ChessReservedReachable.white_past, solve_eq,
    ChessCompactSearch.search_spec _ _ _ ChessReservedReachable.white_past]
  apply necessary .white n
  exact ChessDrawSearch.draw_nonloss (ChessReservedReachable.white_draw rfl)
theorem actual_black (n : Nat) : evaluate .black n ChessBlackReserveLine.g49 = true := by
  rw [evaluate_eq _ _ _ ChessReservedReachable.black_past, solve_eq,
    ChessCompactSearch.search_spec _ _ _ ChessReservedReachable.black_past]
  apply necessary .black n
  exact ChessDrawSearch.draw_nonloss (ChessReservedReachable.black_draw rfl)

theorem initial_uncertified (c : Color) : ChessReservedWallCheck.certify c initial.pos = false := by cases c <;> decide
theorem old_white_uncertified : ChessKnightEndgameSearch.certificate .white whiteGame = false := by decide
theorem old_black_uncertified : ChessKnightEndgameSearch.certificate .black blackGame = false := by decide

theorem rejects_black : evaluate .black 2 ChessSearchControls.start = false := by
  rw [evaluate_eq _ _ _ (by simp [ChessIrreversible.Past,ChessSearchControls.start])]
  exact ChessSearchControls.rejects_black

#print axioms actual_white
#print axioms actual_black
#print axioms accepts_white
#print axioms accepts_black
#print axioms old_white_uncertified
#print axioms old_black_uncertified
#print axioms initial_uncertified
#print axioms rejects_black
end ChessReservedControls
