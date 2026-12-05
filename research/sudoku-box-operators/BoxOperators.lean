import OMAStatements.S_wp_how_many_puzzles_with_exactly_one_solution_are_minimal

namespace SudokuBoxOperators
open Finset
open scoped BigOperators

/-- An entrywise Gram-matrix certificate controls the squared Euclidean norm
of the transpose on every real vector. Zero rows may be omitted. -/
theorem gram_certificate {I J : Type*} [Fintype I] [Fintype J]
    (A : I → J → ℝ) (w : I → ℝ) (L : ℝ)
    (nonneg : ∀ i j, 0 ≤ A i j) (pos : ∀ i, 0 < w i)
    (cert : ∀ i, (∑ j, A i j * ∑ k, A k j * w k) ≤ L * w i)
    (x : I → ℝ) :
    (∑ j, (∑ i, A i j * x i)^2) ≤ L * ∑ i, (x i)^2 := by
  classical
  have one (j : J) : (∑ i, A i j * x i)^2 ≤
      (∑ i, A i j * w i) * ∑ i, A i j * ((x i)^2 / w i) := by
    apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
    · exact fun i _ => mul_nonneg (nonneg i j) (pos i).le
    · exact fun i _ => mul_nonneg (nonneg i j) (div_nonneg (sq_nonneg _) (pos i).le)
    · intro i _
      apply le_of_eq
      field_simp [ne_of_gt (pos i)]
  calc
    _ ≤ ∑ j, (∑ k, A k j * w k) * ∑ i, A i j * ((x i)^2 / w i) :=
      Finset.sum_le_sum (fun j _ => one j)
    _ = ∑ i, ((x i)^2 / w i) * ∑ j, A i j * ∑ k, A k j * w k := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      simp only [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k _
      ring
    _ ≤ ∑ i, ((x i)^2 / w i) * (L * w i) :=
      Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (cert i)
        (div_nonneg (sq_nonneg _) (pos i).le))
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      field_simp [ne_of_gt (pos i)]

/-- The same squared-norm cap works when a strip is contracted in the
opposite direction. -/
theorem reverse_direction {I J : Type*} [Fintype I] [Fintype J]
    (A : I → J → ℝ) (L : ℝ) (nonneg : 0 ≤ L)
    (bound : ∀ x : I → ℝ, (∑ j, (∑ i, A i j * x i)^2) ≤ L * ∑ i, (x i)^2)
    (y : J → ℝ) :
    (∑ i, (∑ j, A i j * y j)^2) ≤ L * ∑ j, (y j)^2 := by
  classical
  let x (i : I) := ∑ j, A i j * y j
  change (∑ i, (x i)^2) ≤ _
  have identity : (∑ i, (x i)^2) = ∑ j, y j * ∑ i, A i j * x i := by
    calc
      _ = ∑ i, (∑ j, A i j * y j) * x i :=
        Finset.sum_congr rfl (fun i _ => by rw [pow_two])
      _ = _ := by
        simp only [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun i _ => by ring))
  have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ y (fun j => ∑ i, A i j * x i)
  rw [← identity] at cs
  have yn : 0 ≤ ∑ j, (y j)^2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have xn : 0 ≤ ∑ i, (x i)^2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  rcases xn.eq_or_lt with zero | hp
  · rw [← zero]
    exact mul_nonneg nonneg yn
  · apply le_of_mul_le_mul_right (a := ∑ i, (x i)^2) _ hp
    calc
      _ = (∑ i, (x i)^2)^2 := (pow_two _).symm
      _ ≤ _ := cs.trans (mul_le_mul_of_nonneg_left (bound x) yn)
      _ = _ := by ring

/-- Applying a local array contraction leaves every other index available for
later contractions, at the same squared-norm cost. -/
theorem with_other_indices {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]
    (A : I → J → ℝ) (L : ℝ)
    (bound : ∀ x : I → ℝ, (∑ j, (∑ i, A i j * x i)^2) ≤ L * ∑ i, (x i)^2)
    (v : K → I → ℝ) :
    (∑ k, ∑ j, (∑ i, A i j * v k i)^2) ≤ L * ∑ k, ∑ i, (v k i)^2 := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum (fun k _ => bound (v k))

/-- The two directional square bounds can be aggregated over grids without
independence between the two descriptions of a grid. -/
theorem sum_over_grids {G : Type*} [Fintype G] (count horizontal vertical : G → ℝ)
    (h : ∀ g, 0 ≤ horizontal g) (v : ∀ g, 0 ≤ vertical g)
    (bound : ∀ g, count g ^ 2 ≤ horizontal g * vertical g) :
    (∑ g, count g)^2 ≤ (∑ g, horizontal g) * ∑ g, vertical g :=
  Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun g _ => h g)
    (fun g _ => v g) (fun g _ => bound g)

end SudokuBoxOperators
#print axioms SudokuBoxOperators.gram_certificate
#print axioms SudokuBoxOperators.with_other_indices
#print axioms SudokuBoxOperators.sum_over_grids

#print axioms SudokuBoxOperators.reverse_direction
