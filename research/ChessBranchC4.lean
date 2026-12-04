import ChessBranchRoots
import ChessBareSafe00000

namespace ChessBranchC4
open OMA.S_wp_first_move_advantage_in_chess ChessSafetyGraph ChessPawnRoomLine ChessBranchRoots

theorem safe : Safe .white (play p51 moveC4) := by
  rw [rootC4]
  exact ChessBareStrategy.safe261

theorem actual : Guarantees .white (ChessBoundedSearch.nonloss .white) (g51.next moveC4) :=
  safe _ rfl

#print axioms safe
end ChessBranchC4
