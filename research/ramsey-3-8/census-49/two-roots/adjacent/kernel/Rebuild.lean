import Bridge

/-! Reconstruct the regular graph directly from a core and its rows. -/
open Finset SimpleGraph RamseyNumbers
open OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2
namespace NextRoot

set_option maxHeartbeats 1800000 in
theorem reconstruct (forty : Forty)
    {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
    (D : SimpleGraph V) [DecidableRel D.Adj] (y : V) (M : I → Finset V)
    (n : Fintype.card V = 20) (num : Fintype.card I = 7) (tri : D.CliqueFree 3)
    (free : Dᶜ.CliqueFree 7) (dy : D.degree y = 3)
    (rows : ∀ i, (M i).card = 6) (stable : ∀ i, Dᶜ.IsClique (M i))
    (col : ∀ x, (univ.filter fun i => x ∈ M i).card + D.degree x = 7)
    (limit : ∀ (J : Finset I) (S : Finset V), Dᶜ.IsClique S →
      (∀ a ∈ J, Disjoint (M a) S) → J.card + S.card ≤ 7)
    (cheap : (∑ z ∈ D.neighborFinset y, D.degree z) ≤ 12) : False := by
  classical
  let C (x : V) := univ.filter (fun i => x ∈ M i)
  let Y := univ \ C y
  have cy : (C y).card = 4 := by
    have : (C y).card + D.degree y = 7 := col y
    omega
  have sy : Y.card = 3 := by
    unfold Y
    rw [card_sdiff_of_subset (subset_univ _),card_univ,num,cy]
  have sub (x : V) (hx : x ∈ D.neighborFinset y) : C x ⊆ Y := by
    have e := (D.mem_neighborFinset ..).mp hx
    intro i hi
    exact mem_sdiff.mpr ⟨mem_univ _,fun h => (stable i (mem_filter.mp h).2
      (mem_filter.mp hi).2 e.ne).2 e⟩
  have low (x : V) (hx : x ∈ D.neighborFinset y) : 4 ≤ D.degree x := by
    have := card_le_card (sub x hx)
    have : (C x).card + D.degree x = 7 := col x
    omega
  have exactC (x : V) (hx : x ∈ D.neighborFinset y) : C x = Y := by
    apply eq_of_subset_of_card_le (sub x hx)
    by_contra! bad
    have : (C x).card + D.degree x = 7 := col x
    have z := sum_lt_sum low ⟨x,hx,by omega⟩
    rw [sum_const,card_neighborFinset_eq_degree,dy] at z
    norm_num at z
    omega
  apply realize D y M n num tri free dy rows stable col limit
  intro W fw dw G dec order ht hi reg v w pair sx sz all
  apply no_rectangle forty order ht hi reg v w pair sx sz
  apply all
  intro x hx i ih
  have h : i ∈ Y := mem_sdiff.mpr ⟨mem_univ _,ih⟩
  rw [← exactC x hx] at h
  exact (mem_filter.mp h).2

#print axioms reconstruct
end NextRoot
