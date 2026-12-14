import ChessTradeRows
namespace ChessTrade
open OMA.S_wp_first_move_advantage_in_chess ChessMoveDecisions ChessSparseCandidates ChessGenevaCover
set_option maxRecDepth 22000
set_option maxHeartbeats 160000000

theorem testr1 : testRow r1 = true := by decide +kernel
theorem testr4 : testRow r4 = true := by decide +kernel
theorem testr7 : testRow r7 = true := by decide +kernel
theorem testr10 : testRow r10 = true := by decide +kernel
theorem testr13 : testRow r13 = true := by decide +kernel
theorem testr16 : testRow r16 = true := by decide +kernel
theorem testr19 : testRow r19 = true := by decide +kernel
theorem testr22 : testRow r22 = true := by decide +kernel
theorem testr25 : testRow r25 = true := by decide +kernel
end ChessTrade
