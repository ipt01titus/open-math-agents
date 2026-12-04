import ChessBranchRoots
import ChessBareSafe06224

namespace ChessBranchFxg5
open OMA.S_wp_first_move_advantage_in_chess ChessSafetyGraph ChessPawnRoomLine ChessBranchRoots

theorem safe : Safe .white (play p51 moveFxg5) := by
  rw [rootFxg5]
  exact ChessBareStrategy.safe6693

theorem actual : Guarantees .white (ChessBoundedSearch.nonloss .white) (g51.next moveFxg5) :=
  safe _ rfl

#print axioms safe
end ChessBranchFxg5
