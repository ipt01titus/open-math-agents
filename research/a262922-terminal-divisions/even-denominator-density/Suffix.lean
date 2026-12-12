import Mathlib

/-! Combinatorial steps linking the parity estimate to the length of a suffix.
Use offsets 0,...,k-1 for ordinary steps and k for the reset. -/
namespace A262922.Suffix
open Finset

/-- Each starting point meets a hit or the reset at most W places later. -/
theorem wait_cover {k W : ℕ} (H : Finset ℕ)
    (wait : ∀ i < k, i + W < k → ∃ j ∈ H, i ≤ j ∧ j ≤ i+W) :
    k+1 ≤ (H.card+1)*(W+1) := by
  let F := fun j : ℕ => (range (W+1)).image (fun t => j-t)
  have size : ∀ j, (F j).card ≤ W+1 := by
    intro j
    exact card_image_le.trans (card_range _).le
  have sub : range (k+1) ⊆ (insert k H).biUnion F := by
    intro i hi
    have hi' := mem_range.mp hi
    obtain ⟨j,hj,hij,hji⟩ : ∃ j ∈ insert k H, i ≤ j ∧ j ≤ i+W := by
      by_cases endpt : k ≤ i+W
      · exact ⟨k, mem_insert_self _ _, by omega, endpt⟩
      · obtain ⟨j,hj,hij,hji⟩ := wait i (by omega) (by omega)
        exact ⟨j,mem_insert_of_mem hj,hij,hji⟩
    exact mem_biUnion.mpr ⟨j,hj,mem_image.mpr
      ⟨j-i,mem_range.mpr (by omega),by omega⟩⟩
  calc
    _ = (range (k+1)).card := (card_range _).symm
    _ ≤ _ := card_le_card sub
    _ ≤ ∑ j ∈ insert k H, (F j).card := card_biUnion_le
    _ ≤ (insert k H).card • (W+1) := sum_le_card_nsmul _ _ _ (fun j _ => size j)
    _ ≤ _ := by
      rw [smul_eq_mul]
      exact Nat.mul_le_mul_right _ (card_insert_le _ _)

/-- Use only the divisibility conclusion of the even-hit budget. -/
theorem length_bound {k W Q q : ℕ} (H : Finset ℕ) (pos : 0 < Q) (start : 0 < q)
    (budget : 2^H.card*q ∣ Q)
    (wait : ∀ i < k, i + W < k → ∃ j ∈ H, i ≤ j ∧ j ≤ i+W) :
    k+1 ≤ (Nat.log 2 Q+1)*(W+1) := by
  have le : 2^H.card ≤ Q :=
    (Nat.le_mul_of_pos_right _ start).trans (Nat.le_of_dvd pos budget)
  exact (wait_cover H wait).trans
    (Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.le_log_of_pow_le (by decide) le) 1))

/-- Twice the moment of a product is bounded by the two doubled moments. -/
theorem moment_step (I : Finset ℕ) (E H W : ℕ → ℕ) (a : ℕ)
    (h : ∀ i ∈ I, E i ≤ H i * W i) :
    2 * ∑ i ∈ I, (E i)^a ≤ (∑ i ∈ I, (H i)^(2*a)) + ∑ i ∈ I, (W i)^(2*a) := by
  rw [mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro i hi
  have e := Nat.pow_le_pow_left (h i hi) a
  rw [mul_pow] at e
  rw [mul_comm 2 a, pow_mul, pow_mul]
  have aux (x y : ℕ) : 2*(x*y) ≤ x^2+y^2 := by
    rcases le_total x y with hxy | hyx
    · obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le hxy
      nlinarith
    · obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le hyx
      nlinarith
  exact (Nat.mul_le_mul_left _ e).trans (aux _ _)

#print axioms wait_cover
#print axioms length_bound
#print axioms moment_step
end A262922.Suffix
