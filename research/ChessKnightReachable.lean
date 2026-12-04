import ChessKnightLine
namespace ChessKnightLine
open OMA.S_wp_first_move_advantage_in_chess
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

def exchange : Move := ⟨(0,5),(2,6),none⟩
def recapture : Move := ⟨(2,7),(2,6),none⟩
def takesQueen : Move := ⟨(2,5),(1,6),none⟩

theorem first_legal : Legal p116 exchange := by decide
theorem first_check : InCheck (play p116 exchange).board .black := by decide
theorem only_reply : ChessCompactSearch.moves (play p116 exchange) = [recapture] := by rfl
theorem pinned_queen : ¬ Legal (play p116 exchange) ⟨(1,6),(2,6),none⟩ := by decide

theorem prepared : ChessKnightExchangeCheck.prepared .white p116 = true := by decide
theorem white_draw {g : Game} (pos : g.pos = p116) : ChessBishopRetro.ForcesDraw .white g :=
  ChessKnightExchangeCheck.prepared_draw (by rw [pos]; exact prepared)
theorem twenty_eight : ChessCaptureHistory.material p116.board = 28 := by decide

theorem reachable_exact_draw :
    ∃ g, Played initial 116 g ∧ ChessCaptureHistory.material g.pos.board = 28 ∧
      Guarantees .white (fun o => o = .draw) g ∧ ¬ Dead g.pos :=
  ⟨g116,actual_play,twenty_eight,white_draw rfl,nondead⟩

/-- After ...Rh8 removes the recapturing rook, Nxc7 is mate.
The drawing-preparation checker rejects that empty-reply branch. -/
theorem mate_preparation_rejected : ChessKnightExchangeCheck.prepared .white p118 = false := by decide

#print axioms only_reply
#print axioms prepared
#print axioms reachable_exact_draw
#print axioms mate_preparation_rejected
end ChessKnightLine
