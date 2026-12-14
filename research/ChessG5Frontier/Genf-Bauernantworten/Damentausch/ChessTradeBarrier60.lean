import ChessTradeBarrier
namespace ChessTrade
open ChessGenevaCover
set_option maxRecDepth 26000
set_option maxHeartbeats 300000000
theorem check60 : barrierTest kingTake (trade.next kingTake).pos = true := by
  unfold kingTake
  rw [eq60]
  decide +kernel
#print axioms check60
end ChessTrade
