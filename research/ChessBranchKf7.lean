import ChessBranchRoots
import ChessBareSafe11694

namespace ChessBranchKf7
open OMA.S_wp_first_move_advantage_in_chess ChessSafetyGraph ChessPawnRoomLine ChessBranchRoots

theorem safe : Safe .white (play p51 moveKf7) := by
  rw [rootKf7]
  exact ChessBareStrategy.safe11721

theorem actual : Guarantees .white (ChessBoundedSearch.nonloss .white) (g51.next moveKf7) :=
  safe _ rfl

#print axioms safe
end ChessBranchKf7
