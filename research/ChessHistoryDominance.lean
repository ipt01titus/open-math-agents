import ChessHistorySearch

/-! A non-loss proof at a fresh position works at the same position with any
actual clock or repetition history. More generally, a comparison of capped
repetition counts at reachable positions gives a one-sided cache rule. -/
namespace ChessHistoryDominance
open OMA.S_wp_first_move_advantage_in_chess ChessReachableHistory ChessBoundedSearch

structure Dominates (h g : Game) : Prop where
  pos : g.pos = h.pos
  clock : min 150 g.clock ≤ h.clock
  seen : ∀ p, Reach g.pos p → min 4 (visits p g.earlier) ≤ visits p h.earlier

theorem Dominates.next {g h : Game} (d : Dominates h g) {m : Move} (hm : Legal g.pos m) :
    Dominates (h.next m) (g.next m) := by
  refine ⟨by simp [Game.next,d.pos],?_,?_⟩
  · have hc := d.clock
    simp only [Game.next]
    rw [d.pos]
    split <;> omega
  · intro p hp
    have old := d.seen p (hp.head ⟨m,hm,rfl⟩)
    simp only [Game.next, visits_cons, d.pos]
    split <;> omega

theorem Dominates.repeated {g h : Game} (d : Dominates h g) {n : Nat} (small : n ≤ 5) :
    Repeated n g → Repeated n h := by
  rw [repeated_count,repeated_count]
  have count := d.seen g.pos .refl
  have self : Same g.pos g.pos := ⟨rfl,rfl,rfl,rfl,fun _ => Iff.rfl⟩
  rw [← d.pos]
  simp only [visits_cons,if_pos self]
  omega

theorem Dominates.claim {g h : Game} (d : Dominates h g) :
    CanClaimDraw g → CanClaimDraw h := by
  rintro (r|clock|⟨m,hm,r|clock⟩)
  · exact .inl (d.repeated (by decide) r)
  · exact .inr (.inl (by have := d.clock; omega))
  · exact .inr (.inr ⟨m,d.pos ▸ hm,.inl ((d.next hm).repeated (by decide) r)⟩)
  · exact .inr (.inr ⟨m,d.pos ▸ hm,.inr (by have := (d.next hm).clock; omega)⟩)

/-- A losing checkmate is independent of the history. An additional repetition
or a larger clock may terminate the game with an acceptable draw. -/
theorem Dominates.held {g h : Game} (d : Dominates h g) (c : Color) (n : Nat) :
    Held c n g → Held c n h := by
  induction n generalizing g h with
  | zero => exact id
  | succ n ih =>
    rintro ⟨safe,cont⟩
    refine ⟨d.pos ▸ safe,fun active => ?_⟩
    have back : Active g := by
      refine ⟨d.pos.symm ▸ active.1,d.pos.symm ▸ active.2.1,fun r => active.2.2.1 (d.repeated (by decide) r),?_⟩
      have := active.2.2.2
      have := d.clock
      omega
    have choices := cont back
    by_cases turn : g.pos.turn = c
    · rw [if_pos turn] at choices
      rw [if_pos (d.pos ▸ turn)]
      rcases choices with claim | ⟨m,hm,held⟩
      · exact .inl (d.claim claim)
      · exact .inr ⟨m,d.pos ▸ hm,ih (d.next hm) held⟩
    · rw [if_neg turn] at choices
      rw [if_neg (d.pos ▸ turn)]
      intro m legal
      have hm := d.pos.symm ▸ legal
      exact ih (d.next hm) (choices m hm)

theorem Dominates.nonloss {g h : Game} (d : Dominates h g) (c : Color) :
    Guarantees c (ChessBoundedSearch.nonloss c) g → Guarantees c (ChessBoundedSearch.nonloss c) h := by
  intro wg
  apply (exact_at c h).mpr
  exact d.held c _ (necessary c _ wg)

def fresh (p : Position) : Game := ⟨p,0,[]⟩

theorem dominates_fresh (g : Game) : Dominates g (fresh g.pos) := by
  refine ⟨rfl,by simp [fresh],fun p _ => ?_⟩
  simp [fresh,visits]

theorem fresh_iff (c : Color) (p : Position) :
    Guarantees c (ChessBoundedSearch.nonloss c) (fresh p) ↔
      ∀ g : Game, g.pos = p → Guarantees c (ChessBoundedSearch.nonloss c) g := by
  constructor
  · rintro start g rfl
    exact (dominates_fresh g).nonloss c start
  · exact fun safe => safe (fresh p) rfl

#print axioms Dominates.next
#print axioms Dominates.nonloss
#print axioms fresh_iff
end ChessHistoryDominance
