import Thirty

/-! A necessary witness if perfect play is a win. The prefix contains no
capture and no terminal position. It ends with a legal first capture. -/
namespace FirstCapture
open OMA.S_wp_first_move_advantage_in_chess ChessBoundedSearch

inductive FirstExit : Game → Game → Prop where
  | take {g : Game} (m : Move) : (∀ o, ¬ Ended g o) → Legal g.pos m →
      capture g.pos m → FirstExit g (g.next m)
  | before {g z : Game} (m : Move) : (∀ o, ¬ Ended g o) → Legal g.pos m →
      ¬ capture g.pos m → FirstExit (g.next m) z → FirstExit g z

theorem zero_clock {g z : Game} (h : FirstExit g z) : z.clock = 0 := by
  induction h with
  | take m _ _ c =>
    simp only [Game.next]
    apply if_pos
    exact c.elim Or.inr (fun pawn => Or.inl pawn.1)
  | before _ _ _ _ _ ih => exact ih

/-- If two boundary predicates have different values at the root,
an actual first capture must separate them. -/
theorem distinguish {d : Color} {g : Game} {A B : Game → Prop}
    (pass : Through d A g) (fail : ¬ Through d B g) :
    ∃ z, FirstExit g z ∧ A z ∧ ¬ B z := by
  induction pass with
  | ended e n => exact (fail (.ended e n)).elim
  | claim live t c => exact (fail (.claim live t c)).elim
  | @move g m live t l cap _ ih =>
    by_cases c : capture g.pos m
    · exact ⟨_,.take m live l c,cap c,
        fun b => fail (.move m live t l (fun _ => b) (fun q => (q c).elim))⟩
    · have bad : ¬ Through d B (g.next m) :=
        fun r => fail (.move m live t l (fun x => (c x).elim) (fun _ => r))
      obtain ⟨z,path,a,b⟩ := ih c bad
      exact ⟨z,.before m live l c path,a,b⟩
  | @reply g live t cap _ ih =>
    by_contra absent
    apply fail
    apply Through.reply live t
    · intro m l c
      by_contra b
      exact absent ⟨_,.take m live l c,cap m l c,b⟩
    · intro m l q
      by_contra bad
      obtain ⟨z,path,a,b⟩ := ih m l q bad
      exact absent ⟨z,.before m live l q path,a,b⟩

/-- Any refutation has to survive at least one first capture by either
side, with no mate at that capture and an available recapture if checked. -/
theorem necessary_exit (d : Color) (loss : ¬ Guarantees d (nonloss d) initial) :
    ∃ z, FirstExit initial z ∧ z.clock = 0 ∧ Frontier d z ∧ Unmated d z ∧
      ¬ Guarantees d (nonloss d) z := by
  have bad := mt (splice d initial).mp loss
  obtain ⟨z,path,e,h⟩ := distinguish (capture_frontier d) bad
  exact ⟨z,path,zero_clock path,e,escape_safe e,h⟩

#print axioms distinguish
#print axioms necessary_exit
end FirstCapture
