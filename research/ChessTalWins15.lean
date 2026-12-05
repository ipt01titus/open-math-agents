import ChessTalTacticHistory
import ChessTalTactics15
namespace ChessTalWins15
open OMA.S_wp_first_move_advantage_in_chess ChessTacticalTree ChessTacticalClaims ChessTalTacticHistory ChessTalTactics15
set_option maxHeartbeats 3200000
set_option maxRecDepth 16384
theorem eq15 : (state ⟨(5,4),(4,4),none⟩ ⟨(6,6),(4,4),none⟩ ⟨(6,0),(7,0),none⟩).pos = board15 := ChessSafetyGraph.posEq_sound (by decide +kernel)
theorem wins15 : Guarantees .black (fun o => o = .blackWins) (state ⟨(5,4),(4,4),none⟩ ⟨(6,6),(4,4),none⟩ ⟨(6,0),(7,0),none⟩) := by
  apply win (ss := squares) 7 _ plan15
  · rw [eq15]; exact check15
  · rw [eq15,tags]; decide +kernel
  · have := clock ⟨(5,4),(4,4),none⟩ ⟨(6,6),(4,4),none⟩ ⟨(6,0),(7,0),none⟩; omega
theorem eq16 : (state ⟨(5,4),(4,4),none⟩ ⟨(6,6),(4,4),none⟩ ⟨(6,2),(7,4),none⟩).pos = board16 := ChessSafetyGraph.posEq_sound (by decide +kernel)
theorem wins16 : Guarantees .black (fun o => o = .blackWins) (state ⟨(5,4),(4,4),none⟩ ⟨(6,6),(4,4),none⟩ ⟨(6,2),(7,4),none⟩) := by
  apply win (ss := squares) 5 _ plan16
  · rw [eq16]; exact check16
  · rw [eq16,tags]; decide +kernel
  · have := clock ⟨(5,4),(4,4),none⟩ ⟨(6,6),(4,4),none⟩ ⟨(6,2),(7,4),none⟩; omega
theorem eq17 : (state ⟨(5,4),(4,4),none⟩ ⟨(6,6),(4,4),none⟩ ⟨(6,5),(5,7),none⟩).pos = board17 := ChessSafetyGraph.posEq_sound (by decide +kernel)
theorem wins17 : Guarantees .black (fun o => o = .blackWins) (state ⟨(5,4),(4,4),none⟩ ⟨(6,6),(4,4),none⟩ ⟨(6,5),(5,7),none⟩) := by
  apply win (ss := squares) 7 _ plan17
  · rw [eq17]; exact check17
  · rw [eq17,tags]; decide +kernel
  · have := clock ⟨(5,4),(4,4),none⟩ ⟨(6,6),(4,4),none⟩ ⟨(6,5),(5,7),none⟩; omega
theorem eq18 : (state ⟨(5,4),(4,4),none⟩ ⟨(6,6),(4,4),none⟩ ⟨(7,1),(7,2),none⟩).pos = board18 := ChessSafetyGraph.posEq_sound (by decide +kernel)
theorem wins18 : Guarantees .black (fun o => o = .blackWins) (state ⟨(5,4),(4,4),none⟩ ⟨(6,6),(4,4),none⟩ ⟨(7,1),(7,2),none⟩) := by
  apply win (ss := squares) 7 _ plan18
  · rw [eq18]; exact check18
  · rw [eq18,tags]; decide +kernel
  · have := clock ⟨(5,4),(4,4),none⟩ ⟨(6,6),(4,4),none⟩ ⟨(7,1),(7,2),none⟩; omega
theorem eq19 : (state ⟨(5,4),(4,4),none⟩ ⟨(6,6),(4,4),none⟩ ⟨(7,1),(7,3),none⟩).pos = board19 := ChessSafetyGraph.posEq_sound (by decide +kernel)
theorem wins19 : Guarantees .black (fun o => o = .blackWins) (state ⟨(5,4),(4,4),none⟩ ⟨(6,6),(4,4),none⟩ ⟨(7,1),(7,3),none⟩) := by
  apply win (ss := squares) 7 _ plan19
  · rw [eq19]; exact check19
  · rw [eq19,tags]; decide +kernel
  · have := clock ⟨(5,4),(4,4),none⟩ ⟨(6,6),(4,4),none⟩ ⟨(7,1),(7,3),none⟩; omega
#print axioms wins15
end ChessTalWins15
