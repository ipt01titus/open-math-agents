import ChessBranchRoots
import ChessBareSafe11722

namespace ChessBranchKe7
open OMA.S_wp_first_move_advantage_in_chess ChessSafetyGraph ChessPawnRoomLine ChessBranchRoots

theorem safe : Safe .white (play p51 moveKe7) := by
  rw [rootKe7]
  exact ChessBareStrategy.safe11723

theorem actual : Guarantees .white (ChessBoundedSearch.nonloss .white) (g51.next moveKe7) :=
  safe _ rfl

#print axioms safe
end ChessBranchKe7
