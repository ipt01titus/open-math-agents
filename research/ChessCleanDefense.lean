import ChessCleanCapture
import ChessE5Line

namespace ChessCleanCases
open OMA.S_wp_first_move_advantage_in_chess ChessMoveDecisions ChessExecutable
open ChessCleanCapture ChessE5Line
set_option maxHeartbeats 3200000
set_option maxRecDepth 16384

def nd := ChessDefenseAdvance.packed 0x9ba07009ccc0bc0c00000000000c002000000000000000006060566635410403 .white true false true false none
theorem position_nd : play p15 ⟨(1,7),(3,6),none⟩ = nd := ChessSafetyGraph.posEq_sound (by decide)
theorem direct_nd : noneClean nd = true := by decide +kernel
end ChessCleanCases
