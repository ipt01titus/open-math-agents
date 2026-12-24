import FifthBase
namespace FourCapture.Fifth
open OMA.S_wp_first_move_advantage_in_chess ChessMoveDecisions ChessExecutable
open ChessReachableHistory FirstCapture

set_option maxHeartbeats 48000000
set_option maxRecDepth 65536
theorem mateBlack : (finish .black).pos.turn = .black ∧ Checkmate (finish .black).pos := by decide +kernel
#print axioms mateBlack

end FourCapture.Fifth
