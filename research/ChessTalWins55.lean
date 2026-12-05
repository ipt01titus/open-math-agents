import ChessTalTacticHistory
import ChessTalTactics55
namespace ChessTalWins55
open OMA.S_wp_first_move_advantage_in_chess ChessTacticalTree ChessTacticalClaims ChessTalTacticHistory ChessTalTactics55
set_option maxHeartbeats 3200000
set_option maxRecDepth 16384
theorem eq55 : (state ⟨(6,2),(4,3),none⟩ ⟨(3,4),(5,3),none⟩ ⟨(5,4),(7,2),none⟩).pos = board55 := ChessSafetyGraph.posEq_sound (by decide +kernel)
theorem wins55 : Guarantees .black (fun o => o = .blackWins) (state ⟨(6,2),(4,3),none⟩ ⟨(3,4),(5,3),none⟩ ⟨(5,4),(7,2),none⟩) := by
  apply win (ss := squares) 5 _ plan55
  · rw [eq55]; exact check55
  · rw [eq55,tags]; decide +kernel
  · have := clock ⟨(6,2),(4,3),none⟩ ⟨(3,4),(5,3),none⟩ ⟨(5,4),(7,2),none⟩; omega
theorem eq56 : (state ⟨(6,2),(4,3),none⟩ ⟨(3,4),(5,3),none⟩ ⟨(6,0),(5,0),none⟩).pos = board56 := ChessSafetyGraph.posEq_sound (by decide +kernel)
theorem wins56 : Guarantees .black (fun o => o = .blackWins) (state ⟨(6,2),(4,3),none⟩ ⟨(3,4),(5,3),none⟩ ⟨(6,0),(5,0),none⟩) := by
  apply win (ss := squares) 1 _ plan56
  · rw [eq56]; exact check56
  · rw [eq56,tags]; decide +kernel
  · have := clock ⟨(6,2),(4,3),none⟩ ⟨(3,4),(5,3),none⟩ ⟨(6,0),(5,0),none⟩; omega
theorem eq57 : (state ⟨(6,2),(4,3),none⟩ ⟨(3,4),(5,3),none⟩ ⟨(6,0),(7,0),none⟩).pos = board57 := ChessSafetyGraph.posEq_sound (by decide +kernel)
theorem wins57 : Guarantees .black (fun o => o = .blackWins) (state ⟨(6,2),(4,3),none⟩ ⟨(3,4),(5,3),none⟩ ⟨(6,0),(7,0),none⟩) := by
  apply win (ss := squares) 3 _ plan57
  · rw [eq57]; exact check57
  · rw [eq57,tags]; decide +kernel
  · have := clock ⟨(6,2),(4,3),none⟩ ⟨(3,4),(5,3),none⟩ ⟨(6,0),(7,0),none⟩; omega
theorem eq58 : (state ⟨(6,2),(4,3),none⟩ ⟨(3,4),(5,3),none⟩ ⟨(6,1),(6,2),none⟩).pos = board58 := ChessSafetyGraph.posEq_sound (by decide +kernel)
theorem wins58 : Guarantees .black (fun o => o = .blackWins) (state ⟨(6,2),(4,3),none⟩ ⟨(3,4),(5,3),none⟩ ⟨(6,1),(6,2),none⟩) := by
  apply win (ss := squares) 5 _ plan58
  · rw [eq58]; exact check58
  · rw [eq58,tags]; decide +kernel
  · have := clock ⟨(6,2),(4,3),none⟩ ⟨(3,4),(5,3),none⟩ ⟨(6,1),(6,2),none⟩; omega
theorem eq59 : (state ⟨(6,2),(4,3),none⟩ ⟨(3,4),(5,3),none⟩ ⟨(6,1),(6,3),none⟩).pos = board59 := ChessSafetyGraph.posEq_sound (by decide +kernel)
theorem wins59 : Guarantees .black (fun o => o = .blackWins) (state ⟨(6,2),(4,3),none⟩ ⟨(3,4),(5,3),none⟩ ⟨(6,1),(6,3),none⟩) := by
  apply win (ss := squares) 5 _ plan59
  · rw [eq59]; exact check59
  · rw [eq59,tags]; decide +kernel
  · have := clock ⟨(6,2),(4,3),none⟩ ⟨(3,4),(5,3),none⟩ ⟨(6,1),(6,3),none⟩; omega
#print axioms wins55
end ChessTalWins55
