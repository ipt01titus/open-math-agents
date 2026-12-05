import ChessPletnevGame
import ChessHistoryTrim

namespace ChessPletnev
open OMA.S_wp_first_move_advantage_in_chess ChessExecutable ChessMoveDecisions ChessCheckingMate ChessMasterReplay ChessPawnRoomLine
set_option maxHeartbeats 3200000
set_option maxRecDepth 16384

theorem claim73 : Guarantees .black (fun o => o = .draw) g73 := by
  apply force_claim (g := g73) (c := .black) rfl (m := ⟨(2,0),(3,1),none⟩) (by decide)
  exact Or.inr (Or.inr ⟨⟨(2,0),(3,1),none⟩,by decide,Or.inl (by decide +kernel)⟩)
theorem claim74 : Guarantees .white (fun o => o = .draw) g74 := by
  exact force_claim rfl (m := ⟨(6,1),(6,0),none⟩) (by decide) (Or.inl (by decide +kernel))
theorem claim75 : Guarantees .black (fun o => o = .draw) g75 := by
  exact force_claim rfl (m := ⟨(3,1),(2,0),none⟩) (by decide) (Or.inl (by decide +kernel))
theorem claim76 : Guarantees .white (fun o => o = .draw) g76 := by
  exact force_claim rfl (m := ⟨(6,0),(6,1),none⟩) (by decide) (Or.inl (by decide +kernel))
theorem claim77 : Guarantees .black (fun o => o = .draw) g77 := by
  exact force_claim rfl (m := ⟨(2,0),(6,4),none⟩) (by decide) (Or.inl (by decide +kernel))
theorem noClaimAfterCapture : ¬ CanClaimDraw g78 := by decide +kernel
theorem whiteCouldDraw : Guarantees .white (fun o => o = .draw) g74 ∧ Guarantees .white (fun o => o = .draw) g76 := ⟨claim74,claim76⟩
#print axioms claim73
#print axioms whiteCouldDraw
#print axioms noClaimAfterCapture
end ChessPletnev
