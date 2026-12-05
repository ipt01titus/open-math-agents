import ChessTalTacticHistory
import ChessTalTactics45
namespace ChessTalWins45
open OMA.S_wp_first_move_advantage_in_chess ChessTacticalTree ChessTacticalClaims ChessTalTacticHistory ChessTalTactics45
set_option maxHeartbeats 3200000
set_option maxRecDepth 16384
theorem eq45 : (state ⟨(6,2),(4,3),none⟩ ⟨(3,4),(5,3),none⟩ ⟨(0,1),(0,2),none⟩).pos = board45 := ChessSafetyGraph.posEq_sound (by decide +kernel)
theorem wins45 : Guarantees .black (fun o => o = .blackWins) (state ⟨(6,2),(4,3),none⟩ ⟨(3,4),(5,3),none⟩ ⟨(0,1),(0,2),none⟩) := by
  apply win (ss := squares) 7 _ plan45
  · rw [eq45]; exact check45
  · rw [eq45,tags]; decide +kernel
  · have := clock ⟨(6,2),(4,3),none⟩ ⟨(3,4),(5,3),none⟩ ⟨(0,1),(0,2),none⟩; omega
theorem eq46 : (state ⟨(6,2),(4,3),none⟩ ⟨(3,4),(5,3),none⟩ ⟨(0,1),(0,3),none⟩).pos = board46 := ChessSafetyGraph.posEq_sound (by decide +kernel)
theorem wins46 : Guarantees .black (fun o => o = .blackWins) (state ⟨(6,2),(4,3),none⟩ ⟨(3,4),(5,3),none⟩ ⟨(0,1),(0,3),none⟩) := by
  apply win (ss := squares) 7 _ plan46
  · rw [eq46]; exact check46
  · rw [eq46,tags]; decide +kernel
  · have := clock ⟨(6,2),(4,3),none⟩ ⟨(3,4),(5,3),none⟩ ⟨(0,1),(0,3),none⟩; omega
theorem eq47 : (state ⟨(6,2),(4,3),none⟩ ⟨(3,4),(5,3),none⟩ ⟨(2,1),(2,3),none⟩).pos = board47 := ChessSafetyGraph.posEq_sound (by decide +kernel)
theorem wins47 : Guarantees .black (fun o => o = .blackWins) (state ⟨(6,2),(4,3),none⟩ ⟨(3,4),(5,3),none⟩ ⟨(2,1),(2,3),none⟩) := by
  apply win (ss := squares) 7 _ plan47
  · rw [eq47]; exact check47
  · rw [eq47,tags]; decide +kernel
  · have := clock ⟨(6,2),(4,3),none⟩ ⟨(3,4),(5,3),none⟩ ⟨(2,1),(2,3),none⟩; omega
theorem eq48 : (state ⟨(6,2),(4,3),none⟩ ⟨(3,4),(5,3),none⟩ ⟨(4,3),(2,4),none⟩).pos = board48 := ChessSafetyGraph.posEq_sound (by decide +kernel)
theorem wins48 : Guarantees .black (fun o => o = .blackWins) (state ⟨(6,2),(4,3),none⟩ ⟨(3,4),(5,3),none⟩ ⟨(4,3),(2,4),none⟩) := by
  apply win (ss := squares) 5 _ plan48
  · rw [eq48]; exact check48
  · rw [eq48,tags]; decide +kernel
  · have := clock ⟨(6,2),(4,3),none⟩ ⟨(3,4),(5,3),none⟩ ⟨(4,3),(2,4),none⟩; omega
theorem eq49 : (state ⟨(6,2),(4,3),none⟩ ⟨(3,4),(5,3),none⟩ ⟨(4,3),(3,5),none⟩).pos = board49 := ChessSafetyGraph.posEq_sound (by decide +kernel)
theorem wins49 : Guarantees .black (fun o => o = .blackWins) (state ⟨(6,2),(4,3),none⟩ ⟨(3,4),(5,3),none⟩ ⟨(4,3),(3,5),none⟩) := by
  apply win (ss := squares) 5 _ plan49
  · rw [eq49]; exact check49
  · rw [eq49,tags]; decide +kernel
  · have := clock ⟨(6,2),(4,3),none⟩ ⟨(3,4),(5,3),none⟩ ⟨(4,3),(3,5),none⟩; omega
#print axioms wins45
end ChessTalWins45
