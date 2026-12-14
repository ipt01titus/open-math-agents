import ChessTradeRows
namespace ChessTrade
open OMA.S_wp_first_move_advantage_in_chess ChessMoveDecisions ChessSparseCandidates ChessGenevaCover
set_option maxRecDepth 22000
set_option maxHeartbeats 160000000

theorem testr0 : testRow r0 = true := by decide +kernel
theorem testr3 : testRow r3 = true := by decide +kernel
theorem testr6 : testRow r6 = true := by decide +kernel
theorem testr9 : testRow r9 = true := by decide +kernel
theorem testr12 : testRow r12 = true := by decide +kernel
theorem testr15 : testRow r15 = true := by decide +kernel
theorem testr18 : testRow r18 = true := by decide +kernel
theorem testr21 : testRow r21 = true := by decide +kernel
theorem testr24 : testRow r24 = true := by decide +kernel
end ChessTrade
