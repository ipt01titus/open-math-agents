import ChessTradeBarrier
namespace ChessTrade
open ChessGenevaCover
set_option maxRecDepth 26000
set_option maxHeartbeats 300000000
theorem check62 : barrierTest knightTake (trade.next knightTake).pos = true := by
  unfold knightTake
  rw [eq62]
  decide +kernel
#print axioms check62
end ChessTrade
