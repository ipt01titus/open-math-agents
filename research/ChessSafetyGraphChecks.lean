import ChessSafetyGraph
import ChessPawnRoomFrontier

/-! Positive and negative controls for the exact policy-row checker on positions
from the actual game after 26.a4. -/
namespace ChessSafetyGraphChecks
open OMA.S_wp_first_move_advantage_in_chess ChessSafetyGraph ChessPawnRoomLine
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

private def successors : List Move → List Edge :=
  List.map (fun m => ⟨m,some (play p51 m)⟩)

/-- The set of eight Black responses covers 26.a4. -/
theorem complete : row .white p51 (successors (m52 :: ChessPawnRoomFrontier.remaining)) = true := by decide

/-- Deleting the legal 26...f5 edge invalidates the certificate. -/
theorem missing : row .white p51 (successors ChessPawnRoomFrontier.remaining) = false := by decide

/-- The actual next move is accepted when it points to its exact position. -/
theorem correct_child : row .white p52 [⟨m53,some p53⟩] = true := by decide

/-- A false en-passant field alone invalidates an otherwise matching board. -/
theorem wrong_child_metadata :
    row .white p52 [⟨m53,some {p53 with enPassant := some (0,0)}⟩] = false := by decide

/-- The legal move cannot terminate here by the bare-king rule. -/
theorem false_bare_exit : row .white p52 [⟨m53,none⟩] = false := by decide

#print axioms complete
#print axioms missing
#print axioms wrong_child_metadata
#print axioms false_bare_exit
end ChessSafetyGraphChecks
