import Data417
namespace ChessJoin.B417
open OMA.S_wp_first_move_advantage_in_chess ChessCastleOrder ChessCastleTrade
open ChessRestart ChessSparseCandidates ChessSingleVisits ChessMoveDecisions
set_option maxHeartbeats 260000000
set_option maxRecDepth 32000
theorem valid5 : data5.all Family.valid = true := by decide +kernel
end ChessJoin.B417
