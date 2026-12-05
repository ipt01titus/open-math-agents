import ChessPletnevClaims
import ChessRepetitionClock

namespace ChessPletnevLast
open OMA.S_wp_first_move_advantage_in_chess ChessExecutable ChessMoveDecisions ChessCheckingMate ChessMasterReplay ChessPawnRoomLine
set_option maxHeartbeats 3200000
set_option maxRecDepth 16384

open ChessPletnev ChessRepetitionClock
def intend : Move := ⟨(5,1),(6,1),none⟩
abbrev announced (g : Game) (m : Move) := Repeated 3 (g.next m) ∨ 100 ≤ (g.next m).clock
theorem notYet : ¬ Repeated 3 g86 ∧ g86.clock < 100 := by decide +kernel
theorem uniqueAnnouncement (m : Move) (hm : Legal g86.pos m) : announced g86 m ↔ m = intend := by
  have check : ChessSparseCandidates.allLegal g86.pos (fun a => decide ((Repeated 3 (g86.next a) ∨ 100 ≤ (g86.next a).clock) ↔ a = intend)) = true := by decide +kernel
  exact of_decide_eq_true ((ChessSparseCandidates.allLegal_spec ..).mp check m hm)
theorem claimLast : Guarantees .white (fun o => o = .draw) g86 := by
  have leg : Legal g86.pos intend := by decide
  exact force_claim rfl leg (.inr (.inr ⟨intend,leg,(uniqueAnnouncement intend leg).mpr rfl⟩))
#print axioms uniqueAnnouncement
#print axioms claimLast
end ChessPletnevLast
