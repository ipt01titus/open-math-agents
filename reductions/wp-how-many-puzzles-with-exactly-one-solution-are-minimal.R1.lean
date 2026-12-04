import OMAStatements.S_wp_how_many_puzzles_with_exactly_one_solution_are_minimal

-- Reduction of the labelled minimal Sudoku count. Credit: @ipt01titus
namespace OMA.R_wp_how_many_puzzles_with_exactly_one_solution_are_minimal_R1

open OMA.S_wp_how_many_puzzles_with_exactly_one_solution_are_minimal

/-- Count the central layers after fixing the first row of the completion.
The factor restores all digit labels. Both inequalities are open subgoals. -/
def H1 : Prop :=
  let Normal := {p : Puzzle // IsMinimal p ∧
    ∃ g, IsSolution p g ∧ ∀ j : Digit, g (0, j) = j}
  let central := Nat.card {p : Normal //
    Nat.card {x : Cell // p.val x ≠ none} ∈ Set.Icc 23 30}
  30 * 10 ^ 36 ≤ 362880 * central ∧ 362880 * central ≤ 318 * 10 ^ 35

/-- An independent upper bound for the complementary layers. -/
def H2 : Prop :=
  let Normal := {p : Puzzle // IsMinimal p ∧
    ∃ g, IsSolution p g ∧ ∀ j : Digit, g (0, j) = j}
  let tail := Nat.card {p : Normal //
    Nat.card {x : Cell // p.val x ≠ none} ∉ Set.Icc 23 30}
  362880 * tail ≤ 2 * 10 ^ 35

lemma relabel_solution (e : Equiv.Perm Digit) {p : Puzzle} {g : Grid}
    (hg : IsSolution p g) :
    IsSolution (fun x => e.optionCongr (p x)) (fun x => e (g x)) := by
  refine ⟨fun x y hxy hgroup => e.injective.ne (hg.1 x y hxy hgroup), ?_⟩
  intro x d hx
  have hc : p x = some (e.symm d) := e.optionCongr.injective (by simpa using hx)
  change e (g x) = d
  rw [hg.2 x _ hc, e.apply_symm_apply]

lemma relabel_proper (e : Equiv.Perm Digit) {p : Puzzle} (hp : IsProper p) :
    IsProper (fun x => e.optionCongr (p x)) := by
  obtain ⟨g, hg, hu⟩ := hp
  refine ⟨fun x => e (g x), relabel_solution e hg, ?_⟩
  intro k hk
  have hk' : IsSolution p (fun x => e.symm (k x)) := by
    simpa only [Equiv.optionCongr_symm, Equiv.symm_apply_apply] using relabel_solution e.symm hk
  have h := hu _ hk'
  funext x
  exact e.symm_apply_eq.mp (congrFun h x)

lemma relabel_erase (e : Equiv.Perm Digit) (p : Puzzle) (x : Cell) :
    eraseClue (fun y => e.optionCongr (p y)) x =
      fun y => e.optionCongr (eraseClue p x y) := by
  funext y
  by_cases h : y = x
  · subst y
    simp [eraseClue]
  · simp [eraseClue, Function.update_of_ne h]

lemma relabel_minimal (e : Equiv.Perm Digit) {p : Puzzle} (hp : IsMinimal p) :
    IsMinimal (fun x => e.optionCongr (p x)) := by
  refine ⟨relabel_proper e hp.1, ?_⟩
  intro x hx he
  have hx' : p x ≠ none := fun h => hx (by simp [h])
  rw [relabel_erase] at he
  apply hp.2 x hx'
  simpa only [Equiv.optionCongr_symm, Equiv.symm_apply_apply] using relabel_proper e.symm he

/-- The first row of the completed grid distinguishes all digit relabelings,
even when the puzzle itself contains no clues in that row. -/
lemma count_normalized :
    minimalCount = 362880 * Nat.card {p : Puzzle // IsMinimal p ∧
      ∃ g, IsSolution p g ∧ ∀ j : Digit, g (0, j) = j} := by
  classical
  let Normal := {p : Puzzle // IsMinimal p ∧
    ∃ g, IsSolution p g ∧ ∀ j : Digit, g (0, j) = j}
  let expand : Equiv.Perm Digit × Normal → {p : Puzzle // IsMinimal p} :=
    fun ⟨e, p⟩ => ⟨fun x => e.optionCongr (p.val x), relabel_minimal e p.property.1⟩
  have inj : Function.Injective expand := by
    rintro ⟨e, p⟩ ⟨f, q⟩ heq
    have same : (fun x => e.optionCongr (p.val x)) = (fun x => f.optionCongr (q.val x)) :=
      congrArg Subtype.val heq
    obtain ⟨g, hg, hrow⟩ := p.property.2
    obtain ⟨k, hk, krow⟩ := q.property.2
    have hg' := relabel_solution e hg
    rw [same] at hg'
    have hsol := (relabel_proper f q.property.1.1).unique hg' (relabel_solution f hk)
    have hef : e = f := by
      apply Equiv.ext
      intro j
      simpa only [hrow, krow] using congrFun hsol (0, j)
    subst f
    have hpq : p = q := by
      apply Subtype.ext
      funext x
      exact e.optionCongr.injective (congrFun same x)
    subst q
    rfl
  have surj : Function.Surjective expand := by
    intro p
    obtain ⟨g, hg, _⟩ := p.property.1
    have hi : Function.Injective (fun j : Digit => g (0, j)) := by
      intro i j h
      by_contra hij
      exact hg.1 (0, i) (0, j) (fun he => hij (congrArg Prod.snd he)) (Or.inl rfl) h
    let e : Equiv.Perm Digit := Equiv.ofBijective (fun j : Digit => g (0, j))
      ⟨hi, Finite.surjective_of_injective hi⟩
    let q : Normal := ⟨fun x => e.symm.optionCongr (p.val x),
      relabel_minimal e.symm p.property, fun x => e.symm (g x),
      relabel_solution e.symm hg, fun j => e.symm_apply_apply j⟩
    refine ⟨(e, q), Subtype.ext ?_⟩
    funext x
    exact e.optionCongr.apply_symm_apply (p.val x)
  have hc := Nat.card_congr (Equiv.ofBijective expand ⟨inj, surj⟩)
  have hperm : Nat.card (Equiv.Perm Digit) = 362880 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
    decide
  rw [Nat.card_prod, hperm] at hc
  exact hc.symm

theorem main : H1 → H2 → type_of% @OMA.S_wp_how_many_puzzles_with_exactly_one_solution_are_minimal.main := by
  classical
  intro hcentral htail
  let Normal := {p : Puzzle // IsMinimal p ∧
    ∃ g, IsSolution p g ∧ ∀ j : Digit, g (0, j) = j}
  let C (p : Normal) : Prop := Nat.card {x : Cell // p.val x ≠ none} ∈ Set.Icc 23 30
  have split := Nat.card_congr (Equiv.sumCompl C)
  rw [Nat.card_sum] at split
  change 30 * 10 ^ 36 ≤ 362880 * Nat.card {p : Normal // C p} ∧
    362880 * Nat.card {p : Normal // C p} ≤ 318 * 10 ^ 35 at hcentral
  change 362880 * Nat.card {p : Normal // ¬ C p} ≤ 2 * 10 ^ 35 at htail
  rw [count_normalized]
  change 30 * 10 ^ 36 ≤ 362880 * Nat.card Normal ∧ 362880 * Nat.card Normal ≤ 32 * 10 ^ 36
  rw [← split, Nat.mul_add]
  omega

end OMA.R_wp_how_many_puzzles_with_exactly_one_solution_are_minimal_R1
