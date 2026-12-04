import ChessGuardedBranchTable

/-! The guarded-region strategy applies to the actual position after 26...fxg5.
Recapturing with the f-pawn gives a 14-ply certificate against all replies. -/
namespace ChessGuardedBranchEntry
open OMA.S_wp_first_move_advantage_in_chess ChessGuardedEntry ChessGuardedBranchTable

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem forced_entry : Route ChessGuardedUnion.policy 14 ChessGuardedLine.q2 := by
  have pos : ChessGuardedLine.q2 = startPosition :=
    ChessGuardedFortress.equalPosition_sound (by decide)
  have length : startDepth = 14 := by decide
  rw [pos, ← length]
  exact starting_route

theorem nonloss {g : Game} (pos : g.pos = ChessGuardedLine.q2) :
    Guarantees .white (ChessBoundedSearch.nonloss .white) g :=
  ChessGuardedEntry.nonloss ChessGuardedUnion.policy ChessGuardedUnion.checked forced_entry g pos

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
/-- White can force entry after the earlier bishop capture by immediately recapturing. -/
theorem after_bishop_capture : Route ChessGuardedUnion.policy 15 ChessPawnRoomEntry.afterEarlyCapture := by
  let m : Move := ⟨(5,3),(6,4),none⟩
  apply Route.own m (by decide) (by decide)
  have eq : play ChessPawnRoomEntry.afterEarlyCapture m = ChessGuardedLine.q2 :=
    ChessGuardedFortress.equalPosition_sound (by decide)
  exact eq ▸ forced_entry

theorem after_bishop_nonloss {g : Game} (pos : g.pos = ChessPawnRoomEntry.afterEarlyCapture) :
    Guarantees .white (ChessBoundedSearch.nonloss .white) g :=
  ChessGuardedEntry.nonloss ChessGuardedUnion.policy ChessGuardedUnion.checked after_bishop_capture g pos

#print axioms after_bishop_capture
#print axioms after_bishop_nonloss
#print axioms forced_entry
#print axioms nonloss
end ChessGuardedBranchEntry
