import ChessEarlierRoots
import ChessEarlierSafe01495

namespace ChessEarlierF5
open OMA.S_wp_first_move_advantage_in_chess ChessSafetyGraph ChessPawnRoomLine ChessBranchRoots

theorem safe : Safe .white (play p49 m52) := by
  rw [ChessEarlierRoots.rootF5]
  exact ChessEarlierStrategy.safe1521

theorem actual : Guarantees .white (ChessBoundedSearch.nonloss .white) (g49.next m52) := safe _ rfl

#print axioms safe
end ChessEarlierF5
