import ChessBranchRoots
import ChessBareSafe02752

namespace ChessBranchKd7
open OMA.S_wp_first_move_advantage_in_chess ChessSafetyGraph ChessPawnRoomLine ChessBranchRoots

theorem safe : Safe .white (play p51 moveKd7) := by
  rw [rootKd7]
  exact ChessBareStrategy.safe3223

theorem actual : Guarantees .white (ChessBoundedSearch.nonloss .white) (g51.next moveKd7) :=
  safe _ rfl

#print axioms safe
end ChessBranchKd7
