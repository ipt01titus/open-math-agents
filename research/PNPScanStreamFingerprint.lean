import Mathlib

/-! Indexed bit-polynomial fingerprints for equality on two input tables. -/
namespace ScanStreamFingerprint
open Polynomial
variable {K : Type} [Field K]

noncomputable def poly (K : Type) [Field K] : List Bool → K[X]
  | [] => 0
  | b::bs => C (if b then 1 else 0) + X * poly K bs

theorem poly_injective (a b : List Bool) (len : a.length = b.length)
    (h : poly K a = poly K b) : a = b := by
  induction a generalizing b with
  | nil => simpa using len.symm
  | cons u us ih =>
    cases b with
    | nil => simp at len
    | cons v vs =>
      have c := congrArg (fun p : K[X] => p.eval 0) h
      change (poly K (u::us)).eval 0 = (poly K (v::vs)).eval 0 at c
      simp only [poly, eval_add, eval_C, eval_mul, eval_X, zero_mul, add_zero] at c
      have uv : u = v := by
        cases u <;> cases v <;> simp_all
      subst v
      simp only [poly, add_right_inj] at h
      exact congrArg (List.cons u) (ih vs (by simpa using len) (mul_left_cancel₀ X_ne_zero h))

theorem degree_bound (a : List Bool) : (poly K a).natDegree ≤ a.length - 1 := by
  induction a with
  | nil => simp [poly]
  | cons u us ih =>
    cases us with
    | nil => cases u <;> simp [poly]
    | cons v vs =>
      apply (natDegree_add_le _ _).trans
      apply max_le
      · cases u <;> simp
      · apply natDegree_mul_le.trans
        simp only [natDegree_X]
        simp only [List.length_cons] at ih ⊢
        omega

open scoped Classical in
theorem collisions (a b : List Bool) (len : a.length = b.length) (diff : a ≠ b)
    (domain : Finset K) :
    (domain.filter fun z => (poly K a).eval z = (poly K b).eval z).card ≤ a.length - 1 := by
  classical
  let d := poly K a - poly K b
  have hn : d ≠ 0 := sub_ne_zero.mpr (fun eq => diff (poly_injective a b len eq))
  calc
    _ ≤ d.roots.toFinset.card := by
      apply Finset.card_le_card
      intro z hz
      have e := (Finset.mem_filter.mp hz).2
      simpa only [Multiset.mem_toFinset, mem_roots hn, IsRoot, d, eval_sub, sub_eq_zero] using e
    _ ≤ d.roots.card := Multiset.toFinset_card_le _
    _ ≤ d.natDegree := Polynomial.card_roots' _
    _ ≤ _ := (natDegree_sub_le _ _).trans (max_le (degree_bound a) (len ▸ degree_bound b))

#print axioms collisions
end ScanStreamFingerprint
