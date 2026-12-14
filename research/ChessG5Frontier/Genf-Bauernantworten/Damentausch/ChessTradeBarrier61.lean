import ChessTradeBarrier
namespace ChessTrade
open ChessGenevaCover
set_option maxRecDepth 26000
set_option maxHeartbeats 300000000
theorem check61 : barrierTest bishopTake (trade.next bishopTake).pos = true := by
  unfold bishopTake
  rw [eq61]
  decide +kernel
#print axioms check61
end ChessTrade
