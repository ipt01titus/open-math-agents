import ChessResetBlocks

/-! Both polarities of local certificates. No move ranking is required,
even to certify a forced win against a defender. Credit: @ipt01titus. -/
namespace ChessResetDual
open OMA.S_wp_first_move_advantage_in_chess ChessResetBlocks
open BlockCount.ChessKingsPersist BlockCount.ChessFacingBudget
open BlockCount.ChessCaptureHistory

theorem floor_two (p : Position) (v : Valid p) : 2 ≤ budget p := by
  obtain ⟨w,hw⟩ := v.kings .white
  obtain ⟨b,hb⟩ := v.kings .black
  have wb : w ≠ b := by intro h; subst w; simp [hb] at hw
  have sub : ({w,b} : Finset Square) ⊆ Finset.univ := by simp
  have h := Finset.sum_le_sum_of_subset_of_nonneg (f := fun t => occupied (p.board t)) sub
    (by intro t _ _; exact occ_nonnegative _)
  change _ ≤ material p.board at h
  simp [wb,hw,hb,occupied] at h
  exact h.trans (material_le_budget p)

/-- Compare the two test sets only on valid positions. No condition on
malformed boards. Disagreement in one round needs strictly less budget. -/
theorem compare (d : Color) (S T : Position → Prop)
    (lo : ∀ p, Valid p → S p → Block d S 100 p)
    (hi : ∀ p, Valid p → Block d T 100 p → T p)
    (p : Position) (v : Valid p) : S p → T p := by
  suffices ∀ i : Nat, ∀ q, Valid q → budget q < (i : ℤ) + 2 → S q → T q from
    this (budget p).toNat p v (by omega)
  intro i
  induction i with
  | zero =>
    intro q w lt
    have := floor_two q w
    omega
  | succ i ih =>
    intro q w lt s
    exact hi q w (transfer d S T 100 q w (fun x u h => ih x u (by omega)) (lo q w s))

/-- A set of positions forced to be lost. Against the defender, force
mate or another member within one block, respecting every draw right. -/
def Losing (d : Color) (L : Position → Prop) :=
  ∀ p, Valid p → L p → ¬ Block d (fun q => ¬ L q) 100 p

theorem attack_iff (d : Color) (p : Position) (v : Valid p) :
    ChessClockAttack.Attack d p 0 ↔ ∃ L, L p ∧ Losing d L := by
  classical
  constructor
  · intro a
    refine ⟨fun q => ChessClockAttack.Attack d q 0,a,?_⟩
    exact fun q _ attack block => (fixed d q).mp block attack
  · rintro ⟨L,mem,h⟩
    by_contra safe
    have out := compare d (Safe d) (fun q => ¬ L q)
      (fun q _ => (fixed d q).mpr) (fun q valid b l => h q valid l b) p v safe
    exact out mem

theorem refutation : (¬ (type_of% @OMA.S_wp_first_move_advantage_in_chess.main)) ↔
    ∃ d L, L initial.pos ∧ Losing d L := by
  classical
  rw [ChessClockRoot.exact_root]
  constructor
  · intro no
    by_cases w : ChessClockAttack.Attack .white initial.pos 0
    · exact ⟨.white,(attack_iff .white _ initial_valid).mp w⟩
    · exact ⟨.black,(attack_iff .black _ initial_valid).mp
        (Classical.byContradiction fun b => no ⟨w,b⟩)⟩
  · rintro ⟨d,h⟩ both
    have a := (attack_iff d _ initial_valid).mpr h
    cases d
    · exact both.1 a
    · exact both.2 a

#print axioms refutation
end ChessResetDual
