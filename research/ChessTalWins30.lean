import ChessTalTacticHistory
import ChessTalTactics30
namespace ChessTalWins30
open OMA.S_wp_first_move_advantage_in_chess ChessTacticalTree ChessTacticalClaims ChessTalTacticHistory ChessTalTactics30
set_option maxHeartbeats 3200000
set_option maxRecDepth 16384
theorem eq30 : (state ⟨(5,4),(5,7),none⟩ ⟨(0,7),(5,7),none⟩ ⟨(6,2),(4,1),none⟩).pos = board30 := ChessSafetyGraph.posEq_sound (by decide +kernel)
theorem wins30 : Guarantees .black (fun o => o = .blackWins) (state ⟨(5,4),(5,7),none⟩ ⟨(0,7),(5,7),none⟩ ⟨(6,2),(4,1),none⟩) := by
  apply win (ss := squares) 3 _ plan30
  · rw [eq30]; exact check30
  · rw [eq30,tags]; decide +kernel
  · have := clock ⟨(5,4),(5,7),none⟩ ⟨(0,7),(5,7),none⟩ ⟨(6,2),(4,1),none⟩; omega
theorem eq31 : (state ⟨(5,4),(5,7),none⟩ ⟨(0,7),(5,7),none⟩ ⟨(6,2),(4,3),none⟩).pos = board31 := ChessSafetyGraph.posEq_sound (by decide +kernel)
theorem wins31 : Guarantees .black (fun o => o = .blackWins) (state ⟨(5,4),(5,7),none⟩ ⟨(0,7),(5,7),none⟩ ⟨(6,2),(4,3),none⟩) := by
  apply win (ss := squares) 3 _ plan31
  · rw [eq31]; exact check31
  · rw [eq31,tags]; decide +kernel
  · have := clock ⟨(5,4),(5,7),none⟩ ⟨(0,7),(5,7),none⟩ ⟨(6,2),(4,3),none⟩; omega
theorem eq32 : (state ⟨(5,4),(5,7),none⟩ ⟨(0,7),(5,7),none⟩ ⟨(6,2),(5,0),none⟩).pos = board32 := ChessSafetyGraph.posEq_sound (by decide +kernel)
theorem wins32 : Guarantees .black (fun o => o = .blackWins) (state ⟨(5,4),(5,7),none⟩ ⟨(0,7),(5,7),none⟩ ⟨(6,2),(5,0),none⟩) := by
  apply win (ss := squares) 3 _ plan32
  · rw [eq32]; exact check32
  · rw [eq32,tags]; decide +kernel
  · have := clock ⟨(5,4),(5,7),none⟩ ⟨(0,7),(5,7),none⟩ ⟨(6,2),(5,0),none⟩; omega
theorem eq33 : (state ⟨(5,4),(5,7),none⟩ ⟨(0,7),(5,7),none⟩ ⟨(6,2),(5,4),none⟩).pos = board33 := ChessSafetyGraph.posEq_sound (by decide +kernel)
theorem wins33 : Guarantees .black (fun o => o = .blackWins) (state ⟨(5,4),(5,7),none⟩ ⟨(0,7),(5,7),none⟩ ⟨(6,2),(5,4),none⟩) := by
  apply win (ss := squares) 5 _ plan33
  · rw [eq33]; exact check33
  · rw [eq33,tags]; decide +kernel
  · have := clock ⟨(5,4),(5,7),none⟩ ⟨(0,7),(5,7),none⟩ ⟨(6,2),(5,4),none⟩; omega
theorem eq34 : (state ⟨(5,4),(5,7),none⟩ ⟨(0,7),(5,7),none⟩ ⟨(6,2),(7,0),none⟩).pos = board34 := ChessSafetyGraph.posEq_sound (by decide +kernel)
theorem wins34 : Guarantees .black (fun o => o = .blackWins) (state ⟨(5,4),(5,7),none⟩ ⟨(0,7),(5,7),none⟩ ⟨(6,2),(7,0),none⟩) := by
  apply win (ss := squares) 3 _ plan34
  · rw [eq34]; exact check34
  · rw [eq34,tags]; decide +kernel
  · have := clock ⟨(5,4),(5,7),none⟩ ⟨(0,7),(5,7),none⟩ ⟨(6,2),(7,0),none⟩; omega
#print axioms wins30
end ChessTalWins30
