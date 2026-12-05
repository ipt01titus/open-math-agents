import Mathlib

/-! Exact witness counts for occurrence consistency and a finite isolation inequality. -/
namespace ScanStreamIsolation

noncomputable def occurrenceEquiv {I O : Type} (v : O → I) (all : Function.Surjective v)
    (test : (O → Bool) → Prop) :
    {x : I → Bool // test (x ∘ v)} ≃ {w : O → Bool // test w ∧ ∃ x : I → Bool, x ∘ v = w} := by
  let f : {x : I → Bool // test (x ∘ v)} → {w : O → Bool // test w ∧ ∃ x : I → Bool, x ∘ v = w} :=
    fun x => ⟨x.val ∘ v, x.property, x.val, rfl⟩
  apply Equiv.ofBijective f
  constructor
  · intro x y he
    apply Subtype.ext
    apply funext
    intro i
    obtain ⟨o, rfl⟩ := all i
    exact congrFun (congrArg Subtype.val he) o
  · rintro ⟨w,ok,x,rfl⟩
    exact ⟨⟨x,ok⟩,rfl⟩

private theorem one_point (n : ℕ) :
    n ≤ (if n = 1 then 1 else 0) + n * (n - 1) := by
  rcases n with _ | n
  · decide
  rcases n with _ | n
  · decide
  have h : 1 ≤ n + 2 - 1 := by omega
  calc
    _ ≤ (n + 2) * (n + 2 - 1) := Nat.le_mul_of_pos_right _ h
    _ ≤ _ := Nat.le_add_left _ _

open Finset
open scoped Classical in
theorem isolate {T : Type} (seeds : Finset T) (hits : T → ℕ)
    (mean : seeds.card ≤ 4 * ∑ t ∈ seeds, hits t)
    (pairs : 2 * ∑ t ∈ seeds, hits t * (hits t - 1) ≤ ∑ t ∈ seeds, hits t) :
    seeds.card ≤ 8 * (seeds.filter fun t => hits t = 1).card := by
  classical
  have point := sum_le_sum (s := seeds) (fun t _ => one_point (hits t))
  rw [sum_add_distrib] at point
  have id : (∑ t ∈ seeds, if hits t = 1 then 1 else 0) =
      (seeds.filter fun t => hits t = 1).card := by simp
  rw [id] at point
  omega

/-- On any prescribed set of more points than filters there is a nonempty
support on which no filter has exactly one member. -/
theorem blind_filters {I J : Type} [Fintype I] [Fintype J] (entry : I → J → ZMod 2)
    (few : Fintype.card J < Fintype.card I) :
    ∃ z : I → ZMod 2, z ≠ 0 ∧ ∀ j, ¬ ∃! i, z i ≠ 0 ∧ entry i j ≠ 0 := by
  classical
  let response (x : I → ZMod 2) (j : J) := ∑ i, x i * entry i j
  have fail : ¬ Function.Injective response := by
    intro inj
    have le := Fintype.card_le_of_injective response inj
    simp only [Fintype.card_fun, ZMod.card] at le
    exact (not_le_of_gt few) ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp le)
  simp only [Function.Injective] at fail
  push Not at fail
  obtain ⟨x,y,same,neq⟩ := fail
  refine ⟨x-y, sub_ne_zero.mpr neq, ?_⟩
  intro j hit
  have zero : ∑ i, (x-y) i * entry i j = 0 := by
    simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, sub_eq_zero]
    exact congrFun same j
  obtain ⟨i,hi,unique⟩ := hit
  have single : ∑ k, (x-y) k * entry k j = (x-y) i * entry i j := by
    apply Finset.sum_eq_single i
    · intro k _ hki
      by_contra hn
      have nk := mul_ne_zero_iff.mp hn
      exact hki (unique k nk)
    · simp
  exact mul_ne_zero hi.1 hi.2 (single.symm.trans zero)

#print axioms occurrenceEquiv
#print axioms isolate
#print axioms blind_filters
end ScanStreamIsolation
