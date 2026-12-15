import Test402
import Set402_0
import Set402_1
import Set402_2
import Set402_3
import Set402_4
import Set402_5
import Set402_6
import Set402_7
namespace ChessJoin.B402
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

theorem trade402 (h : Test families) : Safe .black trade :=
  trade_safe (sufficient h)

theorem white_obstruction (h : WhiteWins trade) :
    ∃ f ∈ families, WhiteWins f.rep.endGame := by
  by_contra! no
  exact white_win.mp h (trade402 fun f hf => by
    by_contra lost
    exact no f hf (white_win.mpr lost))

#print axioms tested
#print axioms compression
#print axioms sufficient
#print axioms trade402
#print axioms white_obstruction
end ChessJoin.B402
