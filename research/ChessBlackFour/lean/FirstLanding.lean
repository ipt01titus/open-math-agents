import Combined

namespace BlackFour
open OMA.S_wp_first_move_advantage_in_chess FirstCapture TwoCapture
set_option maxHeartbeats 1500000

private theorem remote : ∀ s : Square, s.2.val < 4 → ¬ inside .black s := by decide

/-- Landing number one may happen arbitrarily late. -/
theorem first_landing : Landings 1 := by
  obtain ⟨I,root,step⟩ := combined
  let W (n : Nat) (p : Position) :=
    n = 0 ∨ n = 1 ∧ ∃ t b, 0 < b ∧ I t b p
  let B (n : Nat) (p : Position) :=
    ¬ Checkmate p ∧ ((∃ s, Legal p s) → ∃ s, Legal p s ∧ W n (play p s))
  refine ⟨fun n g => if g.pos.turn = .black then B n g.pos else W n g.pos,
    ?_,?_⟩
  · exact show W 1 initial.pos from .inr ⟨rfl,4,2,by decide,root⟩
  intro n g h
  by_cases t : g.pos.turn = .black
  · rw [if_pos t] at h
    refine ⟨fun mat => (h.1 mat).elim,?_⟩
    intro live
    rw [if_pos t]
    have has : ∃ s, Legal g.pos s := by
      by_contra absent
      have nc : ¬ InCheck g.pos.board g.pos.turn := fun c => h.1 ⟨c,absent⟩
      exact live .draw (Or.inr ⟨h.1,rfl,Or.inl ⟨nc,absent⟩⟩)
    obtain ⟨s,ls,next⟩ := h.2 has
    have swap : (g.next s).pos.turn = .white := congrArg Color.other t
    refine .inr ⟨s,ls,?_⟩
    dsimp only
    rw [if_neg (show (g.next s).pos.turn ≠ .black by rw [swap]; decide)]
    exact next
  rw [if_neg t] at h
  refine ⟨fun _ => t,?_⟩
  intro _
  rw [if_neg t]
  intro pos m l
  obtain ⟨rfl,k,b,bpos,here⟩ := h.resolve_left (Nat.ne_of_gt pos)
  have swap : (g.next m).pos.turn = .black :=
    congrArg Color.other (FirstCapture.opposite t)
  rw [if_pos swap]
  obtain ⟨safe,cont⟩ := step _ _ _ here (.inr bpos) m l
  refine ⟨safe,fun has => ?_⟩
  obtain ⟨s,ls,next⟩ := cont has
  refine ⟨s,ls,?_⟩
  by_cases enters : 4 ≤ m.dst.2.val
  · exact Or.inl (by rw [spend,if_pos enters])
  · have far := remote _ (Nat.lt_of_not_ge enters)
    refine Or.inr ⟨by rw [spend,if_neg enters],_,_,?_,next⟩
    simp [charge,far,bpos]

#print axioms first_landing
end BlackFour
