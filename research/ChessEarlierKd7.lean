import ChessEarlierRoots
import ChessEarlierSafe01972

namespace ChessEarlierKd7
open OMA.S_wp_first_move_advantage_in_chess ChessSafetyGraph ChessPawnRoomLine ChessBranchRoots

theorem safe : Safe .white (play p49 moveKd7) := by
  rw [ChessEarlierRoots.rootKd7]
  exact ChessEarlierStrategy.safe2189

theorem actual : Guarantees .white (ChessBoundedSearch.nonloss .white) (g49.next moveKd7) := safe _ rfl

#print axioms safe
end ChessEarlierKd7
