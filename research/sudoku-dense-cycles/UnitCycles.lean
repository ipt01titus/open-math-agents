import OMAStatements.S_wp_how_many_puzzles_with_exactly_one_solution_are_minimal

/-! A necessary cycle condition for every individual clue of a minimal Sudoku. -/
namespace SudokuUnitCycles

open OMA.S_wp_how_many_puzzles_with_exactly_one_solution_are_minimal

private lemma erasure_witness {p : Puzzle} {g : Grid} (hp : IsMinimal p) (hg : IsSolution p g)
    {x : Cell} (clue : p x ≠ none) : ∃ h, IsSolution (eraseClue p x) h ∧ h x ≠ g x := by
  by_contra! fixed
  apply hp.2 x clue
  have original : IsSolution (eraseClue p x) g := by
    refine ⟨hg.1, ?_⟩
    intro y d hy
    by_cases same : y = x
    · subst y
      simp [eraseClue] at hy
    · exact hg.2 y d (by simpa [eraseClue, Function.update_of_ne same] using hy)
  refine ⟨g, original, ?_⟩
  intro h hh
  apply hp.1.unique _ hg
  refine ⟨hh.1, ?_⟩
  intro y d hy
  by_cases same : y = x
  · subst y
    exact (fixed h hh).trans (hg.2 x d hy)
  · exact hh.2 y d (by simpa [eraseClue, Function.update_of_ne same] using hy)

private noncomputable def unitDigits (g : Grid) (valid : IsValidGrid g) (u : Digit → Cell)
    (hu : Function.Injective u) (peer : ∀ i j, SameGroup (u i) (u j)) : Equiv.Perm Digit := by
  let f := fun i => g (u i)
  have injective : Function.Injective f := by
    intro i j eq
    by_contra different
    exact valid _ _ (hu.ne different) (peer i j) eq
  exact Equiv.ofBijective f ⟨injective, Finite.surjective_of_injective injective⟩

/-- The original occurrence of a destination's new digit in each of its
units was blank or was the erased cell. -/
theorem erasure_unit_preimage {p : Puzzle} {g h : Grid} {x : Cell}
    (hg : IsSolution p g) (hh : IsSolution (eraseClue p x) h)
    (u : Digit → Cell) (hu : Function.Injective u) (peer : ∀ i j, SameGroup (u i) (u j))
    (i : Digit) (changed : h (u i) ≠ g (u i)) :
    ∃ j, j ≠ i ∧ g (u j) = h (u i) ∧ (u j = x ∨ p (u j) = none) := by
  let old := unitDigits g hg.1 u hu peer
  let j := old.symm (h (u i))
  have digit : g (u j) = h (u i) := old.apply_symm_apply _
  have different : j ≠ i := fun e => changed (by simpa only [e] using digit.symm)
  refine ⟨j, different, digit, ?_⟩
  by_cases erased : u j = x
  · exact Or.inl erased
  right
  cases value : p (u j) with
  | none => rfl
  | some d =>
    have fixed := hh.2 (u j) d (by simpa [eraseClue, Function.update_of_ne erased] using value)
    have equal : h (u j) = h (u i) := fixed.trans ((hg.2 (u j) d value).symm.trans digit)
    exact (hh.1 _ _ (hu.ne different) (peer j i) equal).elim

/-- At every changed destination, the new digit comes from an available
original row and an available original column, simultaneously. -/
theorem erasure_row_column_rectangle {p : Puzzle} {g h : Grid} {x y : Cell}
    (hg : IsSolution p g) (hh : IsSolution (eraseClue p x) h) (changed : h y ≠ g y) :
    (∃ c, c ≠ y.2 ∧ g (y.1,c) = h y ∧ ((y.1,c) = x ∨ p (y.1,c) = none)) ∧
    (∃ r, r ≠ y.1 ∧ g (r,y.2) = h y ∧ ((r,y.2) = x ∨ p (r,y.2) = none)) := by
  constructor
  · exact erasure_unit_preimage hg hh (fun c => (y.1,c)) (fun _ _ e => congrArg Prod.snd e)
      (fun _ _ => Or.inl rfl) y.2 changed
  · exact erasure_unit_preimage hg hh (fun r => (r,y.2)) (fun _ _ e => congrArg Prod.fst e)
      (fun _ _ => Or.inr (Or.inl rfl)) y.1 changed

/-- After erasing a given, the same alternative solution produces a nontrivial
cycle through that cell in each row, column or box containing it. Every other
cell on the cycle was blank. The original digit moves along each directed edge
and has no conflicting untouched given at its destination. -/
theorem minimal_unit_cycles {p : Puzzle} {g : Grid} (hp : IsMinimal p) (hg : IsSolution p g)
    {x : Cell} (clue : p x ≠ none) :
    ∃ h, IsSolution (eraseClue p x) h ∧ h x ≠ g x ∧
      ∀ (u : Digit → Cell), Function.Injective u → (∀ i j, SameGroup (u i) (u j)) →
      ∀ i, u i = x → ∃ σ : Equiv.Perm Digit, σ.IsCycle ∧ σ i ≠ i ∧
      ∀ j, σ j ≠ j → (j = i ∨ p (u j) = none) ∧ h (u (σ j)) = g (u j) ∧
        ∀ z, z ≠ x → p z = some (g (u j)) → SameGroup (u (σ j)) z → u (σ j) = z := by
  classical
  obtain ⟨h, hh, changed⟩ := erasure_witness hp hg clue
  refine ⟨h, hh, changed, ?_⟩
  intro u hu peer i hi
  let old := unitDigits g hg.1 u hu peer
  let new := unitDigits h hh.1 u hu peer
  let τ : Equiv.Perm Digit := old.trans new.symm
  have moved (j : Digit) : h (u (τ j)) = g (u j) := by
    change new (new.symm (old j)) = old j
    exact new.apply_symm_apply _
  have moves_i : τ i ≠ i := by
    intro stalled
    exact changed (by simpa only [stalled, hi] using moved i)
  refine ⟨τ.cycleOf i, τ.isCycle_cycleOf moves_i, ?_, ?_⟩
  · simpa only [Equiv.Perm.cycleOf_apply_self] using moves_i
  intro j hj
  have same : τ.SameCycle i j := by
    by_contra outside
    exact hj (Equiv.Perm.cycleOf_apply_of_not_sameCycle outside)
  have edge : τ.cycleOf i j = τ j := same.cycleOf_apply
  have transfer : h (u (τ.cycleOf i j)) = g (u j) := by rw [edge, moved]
  refine ⟨?_, transfer, ?_⟩
  · by_cases at_clue : j = i
    · exact Or.inl at_clue
    right
    have away : u j ≠ x := fun eq => at_clue (hu (eq.trans hi.symm))
    cases value : p (u j) with
    | none => rfl
    | some d =>
      have unchanged : h (u j) = d := hh.2 _ _ (by simpa [eraseClue, Function.update_of_ne away] using value)
      have original := hg.2 _ _ value
      have eq : h (u (τ.cycleOf i j)) = h (u j) := transfer.trans (original.trans unchanged.symm)
      exact (hj (new.injective eq)).elim
  · intro z away value common
    by_contra different
    have hz : h z = g (u j) := hh.2 _ _ (by simpa [eraseClue, Function.update_of_ne away] using value)
    exact hh.1 _ _ different common (transfer.trans hz.symm)

end SudokuUnitCycles

#print axioms SudokuUnitCycles.minimal_unit_cycles

#print axioms SudokuUnitCycles.erasure_row_column_rectangle
