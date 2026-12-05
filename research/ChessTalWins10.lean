import ChessTalTacticHistory
import ChessTalTactics10
namespace ChessTalWins10
open OMA.S_wp_first_move_advantage_in_chess ChessTacticalTree ChessTacticalClaims ChessTalTacticHistory ChessTalTactics10
set_option maxHeartbeats 3200000
set_option maxRecDepth 16384
theorem eq10 : (state ⟨(5,4),(3,4),none⟩ ⟨(1,6),(3,4),none⟩ ⟨(6,0),(5,0),none⟩).pos = board10 := ChessSafetyGraph.posEq_sound (by decide +kernel)
theorem wins10 : Guarantees .black (fun o => o = .blackWins) (state ⟨(5,4),(3,4),none⟩ ⟨(1,6),(3,4),none⟩ ⟨(6,0),(5,0),none⟩) := by
  apply win (ss := squares) 1 _ plan10
  · rw [eq10]; exact check10
  · rw [eq10,tags]; decide +kernel
  · have := clock ⟨(5,4),(3,4),none⟩ ⟨(1,6),(3,4),none⟩ ⟨(6,0),(5,0),none⟩; omega
theorem eq11 : (state ⟨(5,4),(3,4),none⟩ ⟨(1,6),(3,4),none⟩ ⟨(6,0),(7,0),none⟩).pos = board11 := ChessSafetyGraph.posEq_sound (by decide +kernel)
theorem wins11 : Guarantees .black (fun o => o = .blackWins) (state ⟨(5,4),(3,4),none⟩ ⟨(1,6),(3,4),none⟩ ⟨(6,0),(7,0),none⟩) := by
  apply win (ss := squares) 7 _ plan11
  · rw [eq11]; exact check11
  · rw [eq11,tags]; decide +kernel
  · have := clock ⟨(5,4),(3,4),none⟩ ⟨(1,6),(3,4),none⟩ ⟨(6,0),(7,0),none⟩; omega
theorem eq12 : (state ⟨(5,4),(3,4),none⟩ ⟨(1,6),(3,4),none⟩ ⟨(6,2),(7,4),none⟩).pos = board12 := ChessSafetyGraph.posEq_sound (by decide +kernel)
theorem wins12 : Guarantees .black (fun o => o = .blackWins) (state ⟨(5,4),(3,4),none⟩ ⟨(1,6),(3,4),none⟩ ⟨(6,2),(7,4),none⟩) := by
  apply win (ss := squares) 5 _ plan12
  · rw [eq12]; exact check12
  · rw [eq12,tags]; decide +kernel
  · have := clock ⟨(5,4),(3,4),none⟩ ⟨(1,6),(3,4),none⟩ ⟨(6,2),(7,4),none⟩; omega
theorem eq13 : (state ⟨(5,4),(3,4),none⟩ ⟨(1,6),(3,4),none⟩ ⟨(6,5),(5,7),none⟩).pos = board13 := ChessSafetyGraph.posEq_sound (by decide +kernel)
theorem wins13 : Guarantees .black (fun o => o = .blackWins) (state ⟨(5,4),(3,4),none⟩ ⟨(1,6),(3,4),none⟩ ⟨(6,5),(5,7),none⟩) := by
  apply win (ss := squares) 7 _ plan13
  · rw [eq13]; exact check13
  · rw [eq13,tags]; decide +kernel
  · have := clock ⟨(5,4),(3,4),none⟩ ⟨(1,6),(3,4),none⟩ ⟨(6,5),(5,7),none⟩; omega
theorem eq14 : (state ⟨(5,4),(4,4),none⟩ ⟨(6,6),(4,4),none⟩ ⟨(6,0),(5,0),none⟩).pos = board14 := ChessSafetyGraph.posEq_sound (by decide +kernel)
theorem wins14 : Guarantees .black (fun o => o = .blackWins) (state ⟨(5,4),(4,4),none⟩ ⟨(6,6),(4,4),none⟩ ⟨(6,0),(5,0),none⟩) := by
  apply win (ss := squares) 1 _ plan14
  · rw [eq14]; exact check14
  · rw [eq14,tags]; decide +kernel
  · have := clock ⟨(5,4),(4,4),none⟩ ⟨(6,6),(4,4),none⟩ ⟨(6,0),(5,0),none⟩; omega
#print axioms wins10
end ChessTalWins10
