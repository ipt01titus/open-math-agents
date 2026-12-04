import ChessEarlierRoots
import ChessEarlierSafe03540

namespace ChessEarlierKf8
open OMA.S_wp_first_move_advantage_in_chess ChessSafetyGraph ChessPawnRoomLine ChessBranchRoots

theorem safe : Safe .white (play p49 moveKf8) := by
  rw [ChessEarlierRoots.rootKf8]
  exact ChessEarlierStrategy.safe3610

theorem actual : Guarantees .white (ChessBoundedSearch.nonloss .white) (g49.next moveKf8) := safe _ rfl

#print axioms safe
end ChessEarlierKf8
