import ChessEarlierRoots
import ChessEarlierSafe09110

namespace ChessEarlierKe7
open OMA.S_wp_first_move_advantage_in_chess ChessSafetyGraph ChessPawnRoomLine ChessBranchRoots

theorem safe : Safe .white (play p49 moveKe7) := by
  rw [ChessEarlierRoots.rootKe7]
  exact ChessEarlierStrategy.safe9250

theorem actual : Guarantees .white (ChessBoundedSearch.nonloss .white) (g49.next moveKe7) := safe _ rfl

#print axioms safe
end ChessEarlierKe7
