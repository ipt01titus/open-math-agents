import ChessBranchRoots
import ChessBareSafe01762

namespace ChessBranchKf8
open OMA.S_wp_first_move_advantage_in_chess ChessSafetyGraph ChessPawnRoomLine ChessBranchRoots

theorem safe : Safe .white (play p51 moveKf8) := by
  rw [rootKf8]
  exact ChessBareStrategy.safe2168

theorem actual : Guarantees .white (ChessBoundedSearch.nonloss .white) (g51.next moveKf8) :=
  safe _ rfl

#print axioms safe
end ChessBranchKf8
