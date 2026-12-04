import ChessBranchRoots
import ChessBareSafe02669

namespace ChessBranchKd8
open OMA.S_wp_first_move_advantage_in_chess ChessSafetyGraph ChessPawnRoomLine ChessBranchRoots

theorem safe : Safe .white (play p51 moveKd8) := by
  rw [rootKd8]
  exact ChessBareStrategy.safe2751

theorem actual : Guarantees .white (ChessBoundedSearch.nonloss .white) (g51.next moveKd8) :=
  safe _ rfl

#print axioms safe
end ChessBranchKd8
