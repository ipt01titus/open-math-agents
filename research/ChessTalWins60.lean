import ChessTalTacticHistory
import ChessTalTactics60
namespace ChessTalWins60
open OMA.S_wp_first_move_advantage_in_chess ChessTacticalTree ChessTacticalClaims ChessTalTacticHistory ChessTalTactics60
set_option maxHeartbeats 3200000
set_option maxRecDepth 16384
theorem eq60 : (state ⟨(6,2),(4,3),none⟩ ⟨(3,4),(5,3),none⟩ ⟨(6,5),(5,7),none⟩).pos = board60 := ChessSafetyGraph.posEq_sound (by decide +kernel)
theorem wins60 : Guarantees .black (fun o => o = .blackWins) (state ⟨(6,2),(4,3),none⟩ ⟨(3,4),(5,3),none⟩ ⟨(6,5),(5,7),none⟩) := by
  apply win (ss := squares) 7 _ plan60
  · rw [eq60]; exact check60
  · rw [eq60,tags]; decide +kernel
  · have := clock ⟨(6,2),(4,3),none⟩ ⟨(3,4),(5,3),none⟩ ⟨(6,5),(5,7),none⟩; omega
theorem eq61 : (state ⟨(6,2),(4,3),none⟩ ⟨(3,4),(5,3),none⟩ ⟨(6,5),(7,3),none⟩).pos = board61 := ChessSafetyGraph.posEq_sound (by decide +kernel)
theorem wins61 : Guarantees .black (fun o => o = .blackWins) (state ⟨(6,2),(4,3),none⟩ ⟨(3,4),(5,3),none⟩ ⟨(6,5),(7,3),none⟩) := by
  apply win (ss := squares) 7 _ plan61
  · rw [eq61]; exact check61
  · rw [eq61,tags]; decide +kernel
  · have := clock ⟨(6,2),(4,3),none⟩ ⟨(3,4),(5,3),none⟩ ⟨(6,5),(7,3),none⟩; omega
theorem eq62 : (state ⟨(6,2),(4,3),none⟩ ⟨(3,4),(5,3),none⟩ ⟨(6,5),(7,7),none⟩).pos = board62 := ChessSafetyGraph.posEq_sound (by decide +kernel)
theorem wins62 : Guarantees .black (fun o => o = .blackWins) (state ⟨(6,2),(4,3),none⟩ ⟨(3,4),(5,3),none⟩ ⟨(6,5),(7,7),none⟩) := by
  apply win (ss := squares) 7 _ plan62
  · rw [eq62]; exact check62
  · rw [eq62,tags]; decide +kernel
  · have := clock ⟨(6,2),(4,3),none⟩ ⟨(3,4),(5,3),none⟩ ⟨(6,5),(7,7),none⟩; omega
theorem eq63 : (state ⟨(6,5),(4,6),none⟩ ⟨(3,4),(4,6),none⟩ ⟨(5,4),(5,7),none⟩).pos = board63 := ChessSafetyGraph.posEq_sound (by decide +kernel)
theorem wins63 : Guarantees .black (fun o => o = .blackWins) (state ⟨(6,5),(4,6),none⟩ ⟨(3,4),(4,6),none⟩ ⟨(5,4),(5,7),none⟩) := by
  apply win (ss := squares) 7 _ plan63
  · rw [eq63]; exact check63
  · rw [eq63,tags]; decide +kernel
  · have := clock ⟨(6,5),(4,6),none⟩ ⟨(3,4),(4,6),none⟩ ⟨(5,4),(5,7),none⟩; omega
theorem eq64 : (state ⟨(6,5),(4,6),none⟩ ⟨(3,4),(4,6),none⟩ ⟨(6,0),(5,0),none⟩).pos = board64 := ChessSafetyGraph.posEq_sound (by decide +kernel)
theorem wins64 : Guarantees .black (fun o => o = .blackWins) (state ⟨(6,5),(4,6),none⟩ ⟨(3,4),(4,6),none⟩ ⟨(6,0),(5,0),none⟩) := by
  apply win (ss := squares) 1 _ plan64
  · rw [eq64]; exact check64
  · rw [eq64,tags]; decide +kernel
  · have := clock ⟨(6,5),(4,6),none⟩ ⟨(3,4),(4,6),none⟩ ⟨(6,0),(5,0),none⟩; omega
#print axioms wins60
end ChessTalWins60
