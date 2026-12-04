import ChessEarlierRoots
import ChessEarlierSafe00567

namespace ChessEarlierKd8
open OMA.S_wp_first_move_advantage_in_chess ChessSafetyGraph ChessPawnRoomLine ChessBranchRoots

theorem safe : Safe .white (play p49 moveKd8) := by
  rw [ChessEarlierRoots.rootKd8]
  exact ChessEarlierStrategy.safe594

theorem actual : Guarantees .white (ChessBoundedSearch.nonloss .white) (g49.next moveKd8) := safe _ rfl

#print axioms safe
end ChessEarlierKd8
