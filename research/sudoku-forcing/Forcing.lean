import OMAStatements.S_wp_how_many_puzzles_with_exactly_one_solution_are_minimal

/-! A one-digit forcing criterion for the Sudoku model of Left to Solve. -/
namespace SudokuForcedMatching

open OMA.S_wp_how_many_puzzles_with_exactly_one_solution_are_minimal
open scoped BigOperators

/-- A permutation cannot move any point if the rank strictly increases
along every nontrivial edge. -/
theorem permutation_fixed_of_increasing {α : Type*} [Fintype α] [DecidableEq α]
    (π : Equiv.Perm α) (rank : α → ℕ)
    (rises : ∀ i, π i ≠ i → rank i < rank (π i)) : ∀ i, π i = i := by
  intro i
  by_contra moved
  have monotone : ∀ j, rank j ≤ rank (π j) := by
    intro j
    by_cases fixed : π j = j
    · simp [fixed]
    · exact (rises j fixed).le
  have less : (∑ j : α, rank j) < ∑ j : α, rank (π j) :=
    Finset.sum_lt_sum (fun j _ => monotone j) ⟨i, Finset.mem_univ _, rises i moved⟩
  have equal : (∑ j : α, rank (π j)) = ∑ j : α, rank j := Equiv.sum_comp π rank
  omega

private theorem row_surj {h : Grid} (hh : IsValidGrid h) (r : Digit) :
    Function.Surjective (fun c : Digit => h (r,c)) := by
  apply Finite.surjective_of_injective
  intro c v eq
  by_contra ne
  exact hh (r,c) (r,v) (fun e => ne (congrArg Prod.snd e)) (Or.inl rfl) eq

noncomputable def columns {h : Grid} (hh : IsValidGrid h) (a : Digit) : Equiv.Perm Digit := by
  classical
  let c : Digit → Digit := fun r => Classical.choose (row_surj hh r a)
  have hc : ∀ r, h (r,c r) = a := fun r => Classical.choose_spec (row_surj hh r a)
  have inj : Function.Injective c := by
    intro i j eq
    by_contra different
    exact hh _ _ (fun e => different (congrArg Prod.fst e)) (Or.inr (Or.inl eq))
      ((hc i).trans (hc j).symm)
  exact Equiv.ofBijective c ⟨inj, Finite.surjective_of_injective inj⟩

theorem at_columns {h : Grid} (hh : IsValidGrid h) (a r : Digit) :
    h (r,columns hh a r) = a := Classical.choose_spec (row_surj hh r a)

/-- Index the original columns of digit a by their rows. If any change
permitted in the proposed completed grid goes to a column of higher rank,
all nine occurrences of a agree with the original grid. -/
theorem digit_forced {g h : Grid} (hg : IsValidGrid g) (hh : IsValidGrid h)
    (a : Digit) (rank : Digit → ℕ)
    (allowed : ∀ i j, i ≠ j → h (i,columns hg a j) = a → rank i < rank j) :
    ∀ x : Cell, h x = a ↔ g x = a := by
  let old := columns hg a
  let new := columns hh a
  let π : Equiv.Perm Digit := new.trans old.symm
  have located (i : Digit) : old (π i) = new i := old.apply_symm_apply _
  have fixed := permutation_fixed_of_increasing π rank (fun i moved =>
    allowed i (π i) (Ne.symm moved) (by change h (i,old (π i)) = a; rw [located]; exact at_columns hh a i))
  have same (i : Digit) : old i = new i := by simpa only [fixed i] using located i
  have uniqueCol {f : Grid} (hf : IsValidGrid f) (i j k : Digit) (e : f (i,j) = f (i,k)) :
      j = k := by
    by_contra ne
    exact hf (i,j) (i,k) (fun eq => ne (congrArg Prod.snd eq)) (Or.inl rfl) e
  rintro ⟨i,j⟩
  constructor
  · intro hx
    have pos : j = new i := uniqueCol hh _ _ _ (hx.trans (at_columns hh a i).symm)
    rw [pos, ← same i]
    exact at_columns hg a i
  · intro hx
    have pos : j = old i := uniqueCol hg _ _ _ (hx.trans (at_columns hg a i).symm)
    rw [pos, same i]
    exact at_columns hh a i

end SudokuForcedMatching

#print axioms SudokuForcedMatching.permutation_fixed_of_increasing
#print axioms SudokuForcedMatching.digit_forced
