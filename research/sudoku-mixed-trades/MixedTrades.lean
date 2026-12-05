import OMAStatements.S_wp_how_many_puzzles_with_exactly_one_solution_are_minimal

namespace SudokuMixedTrades
open OMA.S_wp_how_many_puzzles_with_exactly_one_solution_are_minimal

abbrev band (x : Cell) : ℕ := x.1.val / 3
abbrev stack (x : Cell) : ℕ := x.2.val / 3

/-- Independently filled bands glue when each new column pattern is induced by
one common digit permutation on that column of the completed grid. -/
theorem glue_bands {g h : Grid} (valid : IsValidGrid g) (π : Fin 9 → Equiv.Perm Digit)
    (internal : ∀ x y : Cell, x ≠ y →
      (x.1 = y.1 ∨ (band x = band y ∧ stack x = stack y)) → h x ≠ h y)
    (pattern : ∀ x : Cell, ∃ z : Cell, z.2 = x.2 ∧ band z = band x ∧ h x = π x.2 (g z)) :
    IsValidGrid h := by
  intro x y ne group
  rcases group with row | col | box
  · exact internal x y ne (.inl row)
  · by_cases eq : band x = band y
    · exact internal x y ne (.inr ⟨eq, by simp only [stack, col]⟩)
    · obtain ⟨u, uc, ub, hu⟩ := pattern x
      obtain ⟨v, vc, vb, hv⟩ := pattern y
      have uv : u ≠ v := fun e => eq (ub.symm.trans ((congrArg band e).trans vb))
      have diff := valid u v uv (Or.inr (Or.inl (uc.trans (col.trans vc.symm))))
      intro same
      apply diff
      apply (π y.2).injective
      simpa only [hu, hv, col] using same
  · exact internal x y ne (.inr box)

/-- A different completion of a relabelled column system excludes every clue mask
matching both completions. -/
theorem mixed_exclusion {p : Puzzle} {g h : Grid} (original : IsSolution p g)
    (alternative : IsSolution p h) (different : h ≠ g) : ¬ IsProper p :=
  fun unique => different (unique.unique alternative original)

def Subpuzzle (q p : Puzzle) : Prop := ∀ x d, q x = some d → p x = some d

/-- In a minimal puzzle every occupied cell must still be able to change in any
relaxation that contains all global solutions after that clue is erased. -/
theorem erasure_changes_in_relaxation {p : Puzzle} {g : Grid} {x : Cell}
    (minimal : IsMinimal p) (original : IsSolution p g) (occupied : p x ≠ none)
    (allowed : Grid → Prop) (relax : ∀ h, IsSolution (eraseClue p x) h → allowed h) :
    ∃ h, allowed h ∧ h x ≠ g x := by
  by_contra! fixed
  apply minimal.2 x occupied
  have erased : IsSolution (eraseClue p x) g := by
    refine ⟨original.1, ?_⟩
    intro y d clue
    by_cases same : y = x
    · subst y
      simp [eraseClue] at clue
    · exact original.2 y d (by simpa [eraseClue, Function.update_of_ne same] using clue)
  refine ⟨g, erased, ?_⟩
  intro h hh
  apply minimal.1.unique _ original
  refine ⟨hh.1, ?_⟩
  intro y d clue
  by_cases same : y = x
  · subst y
    exact (fixed h (relax h hh)).trans (original.2 x d clue)
  · exact hh.2 y d (by simpa [eraseClue, Function.update_of_ne same] using clue)

/-- The proper subpuzzles of a minimal puzzle equal that puzzle. -/
theorem minimal_antichain {p q : Puzzle} (minimal : IsMinimal p) (proper : IsProper q)
    (sub : Subpuzzle q p) : q = p := by
  funext x
  cases e : q x with
  | some d => exact (sub x d e).symm
  | none =>
    by_contra bad
    have occ : p x ≠ none := fun h => bad h.symm
    obtain ⟨g, original, _⟩ := minimal.1
    obtain ⟨h, erased, changed⟩ := erasure_changes_in_relaxation minimal original occ
      (IsSolution (eraseClue p x)) (fun _ z => z)
    apply changed
    apply congrFun _ x
    apply proper.unique
    · refine ⟨erased.1, ?_⟩
      intro y d clue
      by_cases same : y = x
      · subst y
        simp [e] at clue
      · exact erased.2 y d (by simpa [eraseClue, Function.update_of_ne same] using sub y d clue)
    · exact ⟨original.1, fun y d clue => original.2 y d (sub y d clue)⟩

end SudokuMixedTrades
#print axioms SudokuMixedTrades.glue_bands
#print axioms SudokuMixedTrades.mixed_exclusion
#print axioms SudokuMixedTrades.erasure_changes_in_relaxation
#print axioms SudokuMixedTrades.minimal_antichain
