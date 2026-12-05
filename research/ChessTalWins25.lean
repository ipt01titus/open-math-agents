import ChessTalTacticHistory
import ChessTalTactics25
namespace ChessTalWins25
open OMA.S_wp_first_move_advantage_in_chess ChessTacticalTree ChessTacticalClaims ChessTalTacticHistory ChessTalTactics25
set_option maxHeartbeats 3200000
set_option maxRecDepth 16384
theorem eq25 : (state ⟨(5,4),(5,7),none⟩ ⟨(0,7),(5,7),none⟩ ⟨(0,1),(0,3),none⟩).pos = board25 := ChessSafetyGraph.posEq_sound (by decide +kernel)
theorem wins25 : Guarantees .black (fun o => o = .blackWins) (state ⟨(5,4),(5,7),none⟩ ⟨(0,7),(5,7),none⟩ ⟨(0,1),(0,3),none⟩) := by
  apply win (ss := squares) 5 _ plan25
  · rw [eq25]; exact check25
  · rw [eq25,tags]; decide +kernel
  · have := clock ⟨(5,4),(5,7),none⟩ ⟨(0,7),(5,7),none⟩ ⟨(0,1),(0,3),none⟩; omega
theorem eq26 : (state ⟨(5,4),(5,7),none⟩ ⟨(0,7),(5,7),none⟩ ⟨(2,1),(2,2),none⟩).pos = board26 := ChessSafetyGraph.posEq_sound (by decide +kernel)
theorem wins26 : Guarantees .black (fun o => o = .blackWins) (state ⟨(5,4),(5,7),none⟩ ⟨(0,7),(5,7),none⟩ ⟨(2,1),(2,2),none⟩) := by
  apply win (ss := squares) 5 _ plan26
  · rw [eq26]; exact check26
  · rw [eq26,tags]; decide +kernel
  · have := clock ⟨(5,4),(5,7),none⟩ ⟨(0,7),(5,7),none⟩ ⟨(2,1),(2,2),none⟩; omega
theorem eq27 : (state ⟨(5,4),(5,7),none⟩ ⟨(0,7),(5,7),none⟩ ⟨(2,1),(2,3),none⟩).pos = board27 := ChessSafetyGraph.posEq_sound (by decide +kernel)
theorem wins27 : Guarantees .black (fun o => o = .blackWins) (state ⟨(5,4),(5,7),none⟩ ⟨(0,7),(5,7),none⟩ ⟨(2,1),(2,3),none⟩) := by
  apply win (ss := squares) 5 _ plan27
  · rw [eq27]; exact check27
  · rw [eq27,tags]; decide +kernel
  · have := clock ⟨(5,4),(5,7),none⟩ ⟨(0,7),(5,7),none⟩ ⟨(2,1),(2,3),none⟩; omega
theorem eq28 : (state ⟨(5,4),(5,7),none⟩ ⟨(0,7),(5,7),none⟩ ⟨(6,0),(5,0),none⟩).pos = board28 := ChessSafetyGraph.posEq_sound (by decide +kernel)
theorem wins28 : Guarantees .black (fun o => o = .blackWins) (state ⟨(5,4),(5,7),none⟩ ⟨(0,7),(5,7),none⟩ ⟨(6,0),(5,0),none⟩) := by
  apply win (ss := squares) 1 _ plan28
  · rw [eq28]; exact check28
  · rw [eq28,tags]; decide +kernel
  · have := clock ⟨(5,4),(5,7),none⟩ ⟨(0,7),(5,7),none⟩ ⟨(6,0),(5,0),none⟩; omega
theorem eq29 : (state ⟨(5,4),(5,7),none⟩ ⟨(0,7),(5,7),none⟩ ⟨(6,0),(7,0),none⟩).pos = board29 := ChessSafetyGraph.posEq_sound (by decide +kernel)
theorem wins29 : Guarantees .black (fun o => o = .blackWins) (state ⟨(5,4),(5,7),none⟩ ⟨(0,7),(5,7),none⟩ ⟨(6,0),(7,0),none⟩) := by
  apply win (ss := squares) 5 _ plan29
  · rw [eq29]; exact check29
  · rw [eq29,tags]; decide +kernel
  · have := clock ⟨(5,4),(5,7),none⟩ ⟨(0,7),(5,7),none⟩ ⟨(6,0),(7,0),none⟩; omega
#print axioms wins25
end ChessTalWins25
