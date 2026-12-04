import ChessEarlierRoots
import ChessEarlierSafe07443

namespace ChessEarlierKf7
open OMA.S_wp_first_move_advantage_in_chess ChessSafetyGraph ChessPawnRoomLine ChessBranchRoots

theorem safe : Safe .white (play p49 moveKf7) := by
  rw [ChessEarlierRoots.rootKf7]
  exact ChessEarlierStrategy.safe7759

theorem actual : Guarantees .white (ChessBoundedSearch.nonloss .white) (g49.next moveKf7) := safe _ rfl

#print axioms safe
end ChessEarlierKf7
