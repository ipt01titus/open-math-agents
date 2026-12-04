import ChessBranchClosure
import ChessEarlierC4
import ChessEarlierKf8
import ChessEarlierKd8
import ChessEarlierKd7
import ChessEarlierFxg5
import ChessEarlierKf7
import ChessEarlierKe7
import ChessEarlierF5

/-! Earlier non-loss in the actual game before the pawn advance 25.h4. -/
namespace ChessEarlierClosure
open OMA.S_wp_first_move_advantage_in_chess ChessSafetyGraph ChessPawnRoomLine ChessBoundedSearch

theorem after_h4 : Safe .white p49 := ChessEarlierRoots.assemble
  ChessBranchClosure.before_a4
  ChessEarlierC4.safe ChessEarlierKf8.safe ChessEarlierKd8.safe ChessEarlierKd7.safe ChessEarlierFxg5.safe ChessEarlierKf7.safe ChessEarlierKe7.safe ChessEarlierF5.safe

theorem before_h4 : Safe .white p48 := ChessEarlierRoots.before_h4 after_h4

theorem actual49 : Guarantees .white (nonloss .white) g49 := after_h4 _ rfl
theorem actual48 : Guarantees .white (nonloss .white) g48 := before_h4 _ rfl

theorem reachable : ∃ g, Played initial 48 g ∧ g.pos = p48 ∧ Guarantees .white (nonloss .white) g := by
  obtain ⟨g,pre,board⟩ := ChessBranchClosure.prefix_position 48 7 actual_play (p := p48) rfl
  exact ⟨g,pre,board,before_h4 _ board⟩

#print axioms before_h4
#print axioms actual48
#print axioms reachable
end ChessEarlierClosure
