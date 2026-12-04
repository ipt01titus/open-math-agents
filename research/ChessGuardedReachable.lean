import ChessGuardedKnight
import ChessGuardedMixed
import ChessGuardedLine
import ChessGuardedMixedLine

/-! Two genuine games starting with 26...fxg5 and ending with distinct White
defensive policies. Each of the final positions still admits a mating continuation. -/
namespace ChessGuardedReachable
open OMA.S_wp_first_move_advantage_in_chess ChessGuardedFortress

def knightIndex : ChessGuardedKnight.Index := ((7,7),false,false)
def mixedIndex : ChessGuardedMixed.Index := ((7,7),3,false)

theorem knight_position : ChessGuardedLine.fortress = ChessGuardedKnight.state knightIndex :=
  equalPosition_sound (by decide)

theorem mixed_position : ChessGuardedMixedLine.fortress = ChessGuardedMixed.state mixedIndex :=
  equalPosition_sound (by decide)

theorem knight_nonloss {g : Game} (pos : g.pos = ChessGuardedLine.fortress) :
    Guarantees .white (ChessBoundedSearch.nonloss .white) g :=
  ChessGuardedKnight.nonloss g (i := knightIndex) (by decide) (pos.trans knight_position)

theorem mixed_nonloss {g : Game} (pos : g.pos = ChessGuardedMixedLine.fortress) :
    Guarantees .white (ChessBoundedSearch.nonloss .white) g :=
  ChessGuardedMixed.nonloss g (i := mixedIndex) (by decide) (pos.trans mixed_position)

theorem both_actual :
    (ChessPawnRoomLine.Played initial 63 ChessGuardedLine.game ∧
      Guarantees .white (ChessBoundedSearch.nonloss .white) ChessGuardedLine.game ∧
      ¬ Dead ChessGuardedLine.game.pos) ∧
    (ChessPawnRoomLine.Played initial 63 ChessGuardedMixedLine.game ∧
      Guarantees .white (ChessBoundedSearch.nonloss .white) ChessGuardedMixedLine.game ∧
      ¬ Dead ChessGuardedMixedLine.game.pos) :=
  ⟨⟨ChessGuardedLine.actual_play,knight_nonloss rfl,ChessGuardedLine.nondead⟩,
   ⟨ChessGuardedMixedLine.actual_play,mixed_nonloss rfl,ChessGuardedMixedLine.nondead⟩⟩

set_option maxRecDepth 8192 in
/-- Neither endpoint fits any of the twenty-seven fixed sparse pawn rooms. -/
theorem old_sparse_rejects :
    ChessPawnRoomCheck.sparse .white ChessGuardedLine.fortress = false ∧
    ChessPawnRoomCheck.sparse .white ChessGuardedMixedLine.fortress = false := by decide

#print axioms both_actual
#print axioms old_sparse_rejects
end ChessGuardedReachable
