import ChessPawnScores
namespace ChessPawnScores
open ChessPairIndex
set_option maxHeartbeats 9600000
set_option maxRecDepth 8192
private theorem row0 (u : Fin 20) : checkPair 0 u = true := by
  revert u
  decide +kernel
private theorem row1 (u : Fin 20) : checkPair 1 u = true := by
  revert u
  decide +kernel
private theorem row2 (u : Fin 20) : checkPair 2 u = true := by
  revert u
  decide +kernel
private theorem row3 (u : Fin 20) : checkPair 3 u = true := by
  revert u
  decide +kernel
private theorem row4 (u : Fin 20) : checkPair 4 u = true := by
  revert u
  decide +kernel
private theorem row5 (u : Fin 20) : checkPair 5 u = true := by
  revert u
  decide +kernel
private theorem row6 (u : Fin 20) : checkPair 6 u = true := by
  revert u
  decide +kernel
private theorem row7 (u : Fin 20) : checkPair 7 u = true := by
  revert u
  decide +kernel
theorem pairBound (f : Fin 8) (u : Fin 20) : 2 ≤ points (direct f u) + points (slow f u) := by
  apply certifiedPair
  · have all : ∀ j : Fin 8, singleIndex j < 19 := by decide +kernel
    exact all f
  · fin_cases f
    · exact row0 u
    · exact row1 u
    · exact row2 u
    · exact row3 u
    · exact row4 u
    · exact row5 u
    · exact row6 u
    · exact row7 u
theorem lossForcesWin (f : Fin 8) (u : Fin 20) :
    (points (direct f u) = 0 → points (slow f u) = 2) ∧
    (points (slow f u) = 0 → points (direct f u) = 2) := by
  have le_two (g : OMA.S_wp_first_move_advantage_in_chess.Game) : points g ≤ 2 := by
    classical
    unfold points
    split <;> (try split) <;> decide
  have a := pairBound f u
  have b := le_two (direct f u)
  have c := le_two (slow f u)
  omega
#print axioms pairBound
#print axioms lossForcesWin
end ChessPawnScores
