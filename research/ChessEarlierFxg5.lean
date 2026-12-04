import ChessEarlierRoots
import ChessEarlierSafe05411

namespace ChessEarlierFxg5
open OMA.S_wp_first_move_advantage_in_chess ChessSafetyGraph ChessPawnRoomLine ChessBranchRoots

theorem safe : Safe .white (play p49 moveFxg5) := by
  rw [ChessEarlierRoots.rootFxg5]
  exact ChessEarlierStrategy.safe5642

theorem actual : Guarantees .white (ChessBoundedSearch.nonloss .white) (g49.next moveFxg5) := safe _ rfl

#print axioms safe
end ChessEarlierFxg5
