import ChessBranchC4
import ChessBranchKf8
import ChessBranchKd8
import ChessBranchKd7
import ChessBranchFxg5
import ChessBranchKf7
import ChessBranchKe7

/-! Adversarial non-loss from the middlegame position before 26.a4. -/
namespace ChessBranchClosure
open OMA.S_wp_first_move_advantage_in_chess ChessSafetyGraph ChessPawnRoomLine ChessBoundedSearch

theorem after_a4 : Safe .white p51 := ChessBranchRoots.assemble
  ChessBranchC4.safe ChessBranchKf8.safe ChessBranchKd8.safe ChessBranchKd7.safe ChessBranchFxg5.safe ChessBranchKf7.safe ChessBranchKe7.safe

theorem before_a4 : Safe .white p50 := ChessBranchRoots.before_a4 after_a4

theorem actual51 : Guarantees .white (nonloss .white) g51 := after_a4 _ rfl
theorem actual50 : Guarantees .white (nonloss .white) g50 := before_a4 _ rfl

private theorem history_get {n g h} (path : Played g n h) (k : Nat) :
    (h.pos :: h.earlier)[n+k]? = (g.pos :: g.earlier)[k]? := by
  induction path generalizing k with
  | stop => simp
  | @move g h n m _ _ rest ih =>
    rw [show (n+1)+k = n+(k+1) by omega,ih (k+1)]
    rfl
private theorem split_trace (n k : Nat) {g h : Game}
    (path : Played g (k+n) h) : ∃ t, Played g n t ∧ Played t k h := by
  induction n generalizing g with
  | zero => exact ⟨g,.stop g,path⟩
  | succ n ih =>
    cases path with
    | move m live hm rest =>
      obtain ⟨t,pre,tail⟩ := ih rest
      exact ⟨t,.move m live hm pre,tail⟩
theorem prefix_position (n k : Nat) {s h : Game} (path : Played s (k+n) h)
    {p : Position} (stored : (h.pos :: h.earlier)[k]? = some p) :
    ∃ g, Played s n g ∧ g.pos = p := by
  obtain ⟨g,pre,rest⟩ := split_trace n k path
  have indexed := history_get rest 0
  change (h.pos :: h.earlier)[k+0]? = some g.pos at indexed
  rw [Nat.add_zero,stored] at indexed
  exact ⟨g,pre,(Option.some.inj indexed).symm⟩

/-- A legal 50-ply trace from the official initial game reaches the proved region. -/
theorem reachable : ∃ g, Played initial 50 g ∧ g.pos = p50 ∧ Guarantees .white (nonloss .white) g := by
  obtain ⟨g,pre,board⟩ := prefix_position 50 5 actual_play (p := p50) rfl
  exact ⟨g,pre,board,before_a4 _ board⟩

#print axioms after_a4
#print axioms before_a4
#print axioms actual50
#print axioms reachable
end ChessBranchClosure
