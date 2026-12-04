import ChessKnightEndgameSearch
import ChessKnightPreparation
import ChessBlackKnightPreparation

namespace ChessKnightControls
open OMA.S_wp_first_move_advantage_in_chess ChessBoundedSearch ChessPrunedSearch ChessKnightEndgameSearch
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

theorem white_prepared : ChessKnightExchangeCheck.prepared .white ChessKnightPreparation.position = true := by decide
theorem black_prepared : ChessKnightExchangeCheck.prepared .black ChessBlackKnightPreparation.position = true := by decide
theorem initial_uncertified : ChessKnightExchangeCheck.prepared .white initial.pos = false := by decide

def whiteGame : Game := ⟨ChessKnightPreparation.position,0,[]⟩
def blackGame : Game := ⟨ChessBlackKnightPreparation.position,0,[]⟩

theorem accepts_white (n : Nat) : evaluate .white n whiteGame = true := by
  have past : ChessIrreversible.Past whiteGame := by simp [ChessIrreversible.Past,whiteGame]
  rw [evaluate_eq _ _ _ past, solve_eq, ChessCompactSearch.search_spec _ _ _ past]
  apply necessary .white n
  exact ChessDrawSearch.draw_nonloss (ChessKnightPreparation.white_draw rfl)

theorem accepts_black (n : Nat) : evaluate .black n blackGame = true := by
  have past : ChessIrreversible.Past blackGame := by simp [ChessIrreversible.Past,blackGame]
  rw [evaluate_eq _ _ _ past, solve_eq, ChessCompactSearch.search_spec _ _ _ past]
  apply necessary .black n
  exact ChessDrawSearch.draw_nonloss (ChessBlackKnightPreparation.black_draw rfl)

theorem rejects_black : evaluate .black 2 ChessSearchControls.start = false := by
  rw [evaluate_eq _ _ _ (by simp [ChessIrreversible.Past,ChessSearchControls.start])]
  exact ChessSearchControls.rejects_black

#print axioms white_prepared
#print axioms black_prepared
#print axioms accepts_white
#print axioms accepts_black
#print axioms rejects_black
end ChessKnightControls
