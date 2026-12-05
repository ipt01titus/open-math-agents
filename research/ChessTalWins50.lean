import ChessTalTacticHistory
import ChessTalTactics50
namespace ChessTalWins50
open OMA.S_wp_first_move_advantage_in_chess ChessTacticalTree ChessTacticalClaims ChessTalTacticHistory ChessTalTactics50
set_option maxHeartbeats 3200000
set_option maxRecDepth 16384
theorem eq50 : (state ⟨(6,2),(4,3),none⟩ ⟨(3,4),(5,3),none⟩ ⟨(4,3),(6,4),none⟩).pos = board50 := ChessSafetyGraph.posEq_sound (by decide +kernel)
theorem wins50 : Guarantees .black (fun o => o = .blackWins) (state ⟨(6,2),(4,3),none⟩ ⟨(3,4),(5,3),none⟩ ⟨(4,3),(6,4),none⟩) := by
  apply win (ss := squares) 5 _ plan50
  · rw [eq50]; exact check50
  · rw [eq50,tags]; decide +kernel
  · have := clock ⟨(6,2),(4,3),none⟩ ⟨(3,4),(5,3),none⟩ ⟨(4,3),(6,4),none⟩; omega
theorem eq51 : (state ⟨(6,2),(4,3),none⟩ ⟨(3,4),(5,3),none⟩ ⟨(5,4),(0,4),none⟩).pos = board51 := ChessSafetyGraph.posEq_sound (by decide +kernel)
theorem wins51 : Guarantees .black (fun o => o = .blackWins) (state ⟨(6,2),(4,3),none⟩ ⟨(3,4),(5,3),none⟩ ⟨(5,4),(0,4),none⟩) := by
  apply win (ss := squares) 5 _ plan51
  · rw [eq51]; exact check51
  · rw [eq51,tags]; decide +kernel
  · have := clock ⟨(6,2),(4,3),none⟩ ⟨(3,4),(5,3),none⟩ ⟨(5,4),(0,4),none⟩; omega
theorem eq52 : (state ⟨(6,2),(4,3),none⟩ ⟨(3,4),(5,3),none⟩ ⟨(5,4),(2,4),none⟩).pos = board52 := ChessSafetyGraph.posEq_sound (by decide +kernel)
theorem wins52 : Guarantees .black (fun o => o = .blackWins) (state ⟨(6,2),(4,3),none⟩ ⟨(3,4),(5,3),none⟩ ⟨(5,4),(2,4),none⟩) := by
  apply win (ss := squares) 7 _ plan52
  · rw [eq52]; exact check52
  · rw [eq52,tags]; decide +kernel
  · have := clock ⟨(6,2),(4,3),none⟩ ⟨(3,4),(5,3),none⟩ ⟨(5,4),(2,4),none⟩; omega
theorem eq53 : (state ⟨(6,2),(4,3),none⟩ ⟨(3,4),(5,3),none⟩ ⟨(5,4),(4,4),none⟩).pos = board53 := ChessSafetyGraph.posEq_sound (by decide +kernel)
theorem wins53 : Guarantees .black (fun o => o = .blackWins) (state ⟨(6,2),(4,3),none⟩ ⟨(3,4),(5,3),none⟩ ⟨(5,4),(4,4),none⟩) := by
  apply win (ss := squares) 5 _ plan53
  · rw [eq53]; exact check53
  · rw [eq53,tags]; decide +kernel
  · have := clock ⟨(6,2),(4,3),none⟩ ⟨(3,4),(5,3),none⟩ ⟨(5,4),(4,4),none⟩; omega
theorem eq54 : (state ⟨(6,2),(4,3),none⟩ ⟨(3,4),(5,3),none⟩ ⟨(5,4),(6,4),none⟩).pos = board54 := ChessSafetyGraph.posEq_sound (by decide +kernel)
theorem wins54 : Guarantees .black (fun o => o = .blackWins) (state ⟨(6,2),(4,3),none⟩ ⟨(3,4),(5,3),none⟩ ⟨(5,4),(6,4),none⟩) := by
  apply win (ss := squares) 5 _ plan54
  · rw [eq54]; exact check54
  · rw [eq54,tags]; decide +kernel
  · have := clock ⟨(6,2),(4,3),none⟩ ⟨(3,4),(5,3),none⟩ ⟨(5,4),(6,4),none⟩; omega
#print axioms wins50
end ChessTalWins50
