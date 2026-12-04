import ChessEarlierRoots
import ChessEarlierSafe00000

namespace ChessEarlierC4
open OMA.S_wp_first_move_advantage_in_chess ChessSafetyGraph ChessPawnRoomLine ChessBranchRoots

theorem safe : Safe .white (play p49 moveC4) := by
  rw [ChessEarlierRoots.rootC4]
  exact ChessEarlierStrategy.safe116

theorem actual : Guarantees .white (ChessBoundedSearch.nonloss .white) (g49.next moveC4) := safe _ rfl

#print axioms safe
end ChessEarlierC4
