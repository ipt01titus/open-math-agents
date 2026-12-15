import Data417
namespace ChessJoin.B417
open OMA.S_wp_first_move_advantage_in_chess ChessCastleOrder ChessCastleTrade
open ChessRestart ChessSparseCandidates ChessSingleVisits ChessMoveDecisions
set_option maxHeartbeats 260000000
set_option maxRecDepth 32000
theorem card : families.length = 417 ∧ (Paths families).length = 659 := by decide +kernel
theorem allForces : skipped.all (fun w => (responses w).all (forced families w)) = true := by decide +kernel
theorem allRows : kept.all (covered families) = true := by decide +kernel
#print axioms card
#print axioms allForces
#print axioms allRows
end ChessJoin.B417
