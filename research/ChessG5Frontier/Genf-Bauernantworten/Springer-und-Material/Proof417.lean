import Count417
import Set417_0
import Set417_1
import Set417_2
import Set417_3
import Set417_4
import Set417_5
import Set417_6
import Set417_7
namespace ChessJoin.B417
open OMA.S_wp_first_move_advantage_in_chess ChessCastleOrder ChessCastleTrade
open ChessRestart ChessSparseCandidates ChessSingleVisits ChessMoveDecisions
set_option maxHeartbeats 260000000
set_option maxRecDepth 32000
theorem tested : families.all Family.valid = true := by
  simp only [families, List.all_append, valid0, valid1, valid2, valid3, valid4, valid5, valid6, valid7, Bool.and_true]

theorem compression : Test families ↔ ∀ p ∈ Paths families, Safe .black p.endGame :=
  test_iff tested

theorem sufficient (h : Test families) : Core :=
  table_core tested allRows allForces h

theorem trade417 (h : Test families) : Safe .black trade :=
  trade_safe (sufficient h)

theorem white_obstruction (h : WhiteWins trade) :
    ∃ f ∈ families, WhiteWins f.rep.endGame := by
  by_contra! no
  exact white_win.mp h (trade417 fun f hf => by
    by_contra lost
    exact no f hf (white_win.mpr lost))

#print axioms tested
#print axioms compression
#print axioms sufficient
#print axioms trade417
#print axioms white_obstruction
end ChessJoin.B417
