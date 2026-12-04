import ChessGuardedBranchEntry

/-! The hostile 26...fxg5 branch now has an unbounded strategy for White.
Together with the established 26...f5 result, six explicit replies suffice. -/
namespace ChessGuardedFrontier
open OMA.S_wp_first_move_advantage_in_chess ChessBoundedSearch
open ChessPawnRoomFrontier ChessPawnRoomLine

private def kingTo (s : Square) : Move := ⟨(4,7),s,none⟩

def six : List Move :=
  [kingTo (5,7),kingTo (3,7),kingTo (5,6),kingTo (4,6),kingTo (3,6),ChessPawnRoomEntry.counter]

private theorem residual (m : Move) :
    m ∈ remaining ↔ m = ChessPawnRoomEntry.earlyCapture ∨ m ∈ six := by
  simp only [remaining,six,List.mem_cons,List.mem_nil_iff,or_false]
  tauto

theorem capture_closed :
    Guarantees .white (nonloss .white) (g51.next ChessPawnRoomEntry.earlyCapture) :=
  ChessGuardedBranchEntry.after_bishop_nonloss rfl

theorem six_remaining : Guarantees .white (nonloss .white) g51 ↔
    ∀ m ∈ six, Guarantees .white (nonloss .white) (g51.next m) := by
  rw [seven_remaining]
  constructor
  · intro all m member
    exact all m ((residual m).mpr (.inr member))
  · intro all m member
    rcases (residual m).mp member with rfl | rest
    · exact capture_closed
    · exact all m rest

#print axioms six_remaining
end ChessGuardedFrontier
