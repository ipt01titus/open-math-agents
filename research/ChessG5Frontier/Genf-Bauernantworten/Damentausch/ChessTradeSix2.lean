import ChessTradeRows
namespace ChessTrade
open OMA.S_wp_first_move_advantage_in_chess ChessMoveDecisions ChessSparseCandidates ChessGenevaCover
set_option maxRecDepth 22000
set_option maxHeartbeats 160000000

theorem testr2 : testRow r2 = true := by decide +kernel
theorem testr5 : testRow r5 = true := by decide +kernel
theorem testr8 : testRow r8 = true := by decide +kernel
theorem testr11 : testRow r11 = true := by decide +kernel
theorem testr14 : testRow r14 = true := by decide +kernel
theorem testr17 : testRow r17 = true := by decide +kernel
theorem testr20 : testRow r20 = true := by decide +kernel
theorem testr23 : testRow r23 = true := by decide +kernel
theorem testr26 : testRow r26 = true := by decide +kernel
end ChessTrade
