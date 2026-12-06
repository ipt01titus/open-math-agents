import ChessE5ExactRepresentatives
import ChessE5LineCover
namespace ChessE5Repertoire
open OMA.S_wp_first_move_advantage_in_chess ChessOpeningFrontier ChessFrontierBranches ChessRestart
open ChessE5FreeData ChessE5ExactRepresentatives
theorem criterion : AllLines ↔ Obligations .black pending :=
  ⟨necessary,fun h u v valid => ChessE5LineCover.allLines h u v valid.1 valid.2.2⟩
theorem initialDraw_of_repertoire (h : AllLines) : type_of% @OMA.S_wp_first_move_advantage_in_chess.main :=
  ChessE5FreeRoot.sufficient (criterion.mp h)
theorem reachableWhiteWin (no : ¬ (type_of% @OMA.S_wp_first_move_advantage_in_chess.main)) :
    ∃ u v, Valid u v ∧ Guarantees .white (fun o => o = .whiteWins) (reached u v) := by
  classical
  by_contra! h
  apply no
  apply initialDraw_of_repertoire
  intro u v valid
  by_contra lost
  exact h u v valid (ChessOutcomeDuality.win_iff.mpr lost)
#print axioms reachableWhiteWin
#print axioms criterion
#print axioms initialDraw_of_repertoire
end ChessE5Repertoire
