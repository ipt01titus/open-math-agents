import Mathlib

/-! A packing estimate for a sequence of possible reset indices with
the exponential separation inequality of Clock.apart. -/
namespace A262922.Packing
open Finset

def tower : ℕ → ℕ
  | 0 => 1
  | h+1 => 2^(tower h)

private theorem cost (n : ℕ) (large : 8 ≤ n) :
    1536 * (n+1) ≤ 2^(3*n-1) := by
  induction n, large using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [show 3*(n+1)-1 = 3*n-1+3 by omega, pow_add]
    omega

theorem jump (j r : ℕ) (large : 128 ≤ j)
    (sep : 2^((j-1)/4) < 6*j*r) : 2^(j/16) ≤ r/16 := by
  have b : 6*j*(16*2^(j/16)) ≤ 2^((j-1)/4) := by
    calc
      _ = 96*j*2^(j/16) := by ring
      _ ≤ 1536*(j/16+1)*2^(j/16) :=
        Nat.mul_le_mul_right _ (by omega)
      _ ≤ 2^(3*(j/16)-1)*2^(j/16) :=
        Nat.mul_le_mul_right _ (cost _ (by omega))
      _ = 2^(3*(j/16)-1+j/16) := (pow_add _ _ _).symm
      _ ≤ 2^((j-1)/4) := Nat.pow_le_pow_right (by decide) (by omega)
  by_contra bad
  exact (not_lt_of_ge ((Nat.mul_le_mul_left (6*j)
    (show r ≤ 16*2^(j/16) by omega)).trans b)) sep

theorem large_indices (h : ℕ) (A : Finset ℕ)
    (lg : ∀ j ∈ A, 128 ≤ j) (ub : ∀ j ∈ A, j/16 < tower h)
    (sep : ∀ j ∈ A, ∀ r ∈ A, j < r → 2^((j-1)/4) < 6*j*r) :
    A.card ≤ h := by
  induction h generalizing A with
  | zero =>
    have he : A = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro j hj
      have l := lg j hj
      have u := ub j hj
      rw [tower] at u
      omega
    simp [he]
  | succ h ih =>
    let S := A.filter (fun j => j/16 < tower h)
    let L := A.filter (fun j => tower h ≤ j/16)
    have small : S.card ≤ h := ih S
      (fun j hj => lg j (mem_filter.mp hj).1)
      (fun _ hj => (mem_filter.mp hj).2)
      (fun j hj r hr => sep j (mem_filter.mp hj).1 r (mem_filter.mp hr).1)
    have ordered (j r : ℕ) (hj : j ∈ L) (hr : r ∈ L) (lt : j < r) : False := by
      obtain ⟨ja,jb⟩ := mem_filter.mp hj
      have ra := (mem_filter.mp hr).1
      have x := jump j r (lg j ja) (sep j ja r ra lt)
      have up := ub r ra
      rw [tower] at up
      exact (not_lt_of_ge ((Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) jb).trans x)) up
    have big : L.card ≤ 1 := card_le_one.mpr (by
      intro j hj r hr
      exact le_antisymm (le_of_not_gt (ordered r j hr hj)) (le_of_not_gt (ordered j r hj hr)))
    have cover : A ⊆ S ∪ L := by
      intro j hj
      rcases lt_or_ge (j/16) (tower h) with l | l
      · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨hj,l⟩))
      · exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨hj,l⟩))
    exact (card_le_card cover).trans ((card_union_le S L).trans (Nat.add_le_add small big))

theorem all_indices (h : ℕ) (A : Finset ℕ)
    (ub : ∀ j ∈ A, j/16 < tower h)
    (sep : ∀ j ∈ A, ∀ r ∈ A, j < r → 2^((j-1)/4) < 6*j*r) :
    A.card ≤ 128+h := by
  let L := A.filter (fun j => 128 ≤ j)
  have bound : L.card ≤ h := large_indices h L
    (fun _ hj => (mem_filter.mp hj).2)
    (fun j hj => ub j (mem_filter.mp hj).1)
    (fun j hj r hr => sep j (mem_filter.mp hj).1 r (mem_filter.mp hr).1)
  have cover : A ⊆ range 128 ∪ L := by
    intro j hj
    rcases lt_or_ge j 128 with l | l
    · exact mem_union.mpr (Or.inl (mem_range.mpr l))
    · exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨hj,l⟩))
  exact (card_le_card cover).trans ((card_union_le _ _).trans
    (Nat.add_le_add (by simp) bound))

#print axioms jump
#print axioms large_indices
#print axioms all_indices

/-- Count a family of distinct phases, grouped by the projected seed.
Equally seeded phases with the same reset time have already been
identified by their common slope. -/
theorem phase_count (h : ℕ) (I Y : Finset ℕ) (seed J : ℕ → ℕ)
    (cover : ∀ i ∈ I, seed i ∈ Y)
    (lg : ∀ i ∈ I, 128 ≤ J i) (ub : ∀ i ∈ I, J i / 16 < tower h)
    (uniq : ∀ i ∈ I, ∀ j ∈ I, seed i = seed j → J i = J j → i = j)
    (separate : ∀ i ∈ I, ∀ j ∈ I, seed i = seed j → J i < J j →
      2^((J i-1)/4) < 6*J i*J j) :
    I.card ≤ Y.card * h := by
  let f := fun y : ℕ => I.filter (fun i => seed i = y)
  have bound (y : ℕ) : (f y).card ≤ h := by
    have inj : Set.InjOn J ↑(f y) := by
      intro i hi j hj eq
      obtain ⟨ii,is⟩ := mem_filter.mp hi
      obtain ⟨ji,js⟩ := mem_filter.mp hj
      exact uniq i ii j ji (is.trans js.symm) eq
    rw [← card_image_of_injOn inj]
    apply large_indices
    · intro a ha
      obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
      exact lg i (mem_filter.mp hi).1
    · intro a ha
      obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
      exact ub i (mem_filter.mp hi).1
    · intro a ha b hb lt
      obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hb
      obtain ⟨ii,is⟩ := mem_filter.mp hi
      obtain ⟨ji,js⟩ := mem_filter.mp hj
      exact separate i ii j ji (is.trans js.symm) lt
  have sub : I ⊆ Y.biUnion f := by
    intro i hi
    exact mem_biUnion.mpr ⟨seed i, cover i hi, mem_filter.mpr ⟨hi,rfl⟩⟩
  calc
    I.card ≤ (Y.biUnion f).card := card_le_card sub
    _ ≤ ∑ y ∈ Y, (f y).card := card_biUnion_le
    _ ≤ ∑ _y ∈ Y, h := sum_le_sum (fun y _ => bound y)
    _ = Y.card * h := by simp

/-- Elementary rank estimate with h(k) bounded by k. -/
theorem rank_control (k r : ℕ) (budget : 2^(k-r) ≤ 43*(k+5)) :
    k ≤ max 23 (2*r) := by
  have bigger : ∀ n : ℕ, 12 ≤ n → 43*(2*n+5) < 2^n := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => norm_num
    | succ n hn ih =>
      rw [pow_succ]
      omega
  by_contra bad
  have := bigger (k-r) (by omega)
  omega

#print axioms phase_count
#print axioms rank_control
end A262922.Packing
