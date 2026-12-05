import ChessTalTacticHistory
import ChessTalTactics0
namespace ChessTalWins0
open OMA.S_wp_first_move_advantage_in_chess ChessTacticalTree ChessTacticalClaims ChessTalTacticHistory ChessTalTactics0
set_option maxHeartbeats 3200000
set_option maxRecDepth 16384
theorem eq0 : (state ⟨(2,1),(2,3),none⟩ ⟨(3,4),(5,3),none⟩ ⟨(6,0),(5,0),none⟩).pos = board0 := ChessSafetyGraph.posEq_sound (by decide +kernel)
theorem wins0 : Guarantees .black (fun o => o = .blackWins) (state ⟨(2,1),(2,3),none⟩ ⟨(3,4),(5,3),none⟩ ⟨(6,0),(5,0),none⟩) := by
  apply win (ss := squares) 1 _ plan0
  · rw [eq0]; exact check0
  · rw [eq0,tags]; decide +kernel
  · have := clock ⟨(2,1),(2,3),none⟩ ⟨(3,4),(5,3),none⟩ ⟨(6,0),(5,0),none⟩; omega
theorem eq1 : (state ⟨(2,1),(2,3),none⟩ ⟨(3,4),(5,3),none⟩ ⟨(6,2),(4,3),none⟩).pos = board1 := ChessSafetyGraph.posEq_sound (by decide +kernel)
theorem wins1 : Guarantees .black (fun o => o = .blackWins) (state ⟨(2,1),(2,3),none⟩ ⟨(3,4),(5,3),none⟩ ⟨(6,2),(4,3),none⟩) := by
  apply win (ss := squares) 7 _ plan1
  · rw [eq1]; exact check1
  · rw [eq1,tags]; decide +kernel
  · have := clock ⟨(2,1),(2,3),none⟩ ⟨(3,4),(5,3),none⟩ ⟨(6,2),(4,3),none⟩; omega
theorem eq2 : (state ⟨(2,1),(2,3),none⟩ ⟨(3,4),(5,3),none⟩ ⟨(6,2),(7,0),none⟩).pos = board2 := ChessSafetyGraph.posEq_sound (by decide +kernel)
theorem wins2 : Guarantees .black (fun o => o = .blackWins) (state ⟨(2,1),(2,3),none⟩ ⟨(3,4),(5,3),none⟩ ⟨(6,2),(7,0),none⟩) := by
  apply win (ss := squares) 3 _ plan2
  · rw [eq2]; exact check2
  · rw [eq2,tags]; decide +kernel
  · have := clock ⟨(2,1),(2,3),none⟩ ⟨(3,4),(5,3),none⟩ ⟨(6,2),(7,0),none⟩; omega
theorem eq3 : (state ⟨(2,1),(2,3),none⟩ ⟨(3,4),(5,3),none⟩ ⟨(6,2),(7,4),none⟩).pos = board3 := ChessSafetyGraph.posEq_sound (by decide +kernel)
theorem wins3 : Guarantees .black (fun o => o = .blackWins) (state ⟨(2,1),(2,3),none⟩ ⟨(3,4),(5,3),none⟩ ⟨(6,2),(7,4),none⟩) := by
  apply win (ss := squares) 5 _ plan3
  · rw [eq3]; exact check3
  · rw [eq3,tags]; decide +kernel
  · have := clock ⟨(2,1),(2,3),none⟩ ⟨(3,4),(5,3),none⟩ ⟨(6,2),(7,4),none⟩; omega
theorem eq4 : (state ⟨(5,4),(2,7),none⟩ ⟨(0,7),(2,7),none⟩ ⟨(6,0),(5,0),none⟩).pos = board4 := ChessSafetyGraph.posEq_sound (by decide +kernel)
theorem wins4 : Guarantees .black (fun o => o = .blackWins) (state ⟨(5,4),(2,7),none⟩ ⟨(0,7),(2,7),none⟩ ⟨(6,0),(5,0),none⟩) := by
  apply win (ss := squares) 1 _ plan4
  · rw [eq4]; exact check4
  · rw [eq4,tags]; decide +kernel
  · have := clock ⟨(5,4),(2,7),none⟩ ⟨(0,7),(2,7),none⟩ ⟨(6,0),(5,0),none⟩; omega
#print axioms wins0
end ChessTalWins0
