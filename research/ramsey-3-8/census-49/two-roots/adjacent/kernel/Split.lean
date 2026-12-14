import OneGap

/-! Eliminate the 36-edge seeds in the regular branch by changing the root. -/
open Finset SimpleGraph RamseyNumbers Sixteen
open OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2
namespace NextRoot

theorem lower_regular (solve : SplitThree) : TightThree := by
  intro V I fv dv fi di D dec y M order num tri free lb ub dy mn mx seed maximal sizes column
  classical
  let B := Dᶜ.neighborFinset y
  let K := D.induce (B : Set V)
  by_cases e : D.edgeFinset.card = 49 → K.edgeFinset.card ≤ 35
  · exact solve V I D y M order num tri free lb ub dy mn mx
      ⟨seed.1,seed.2.1,seed.2.2.1,seed.2.2.2,e⟩ maximal sizes column
  have edges : D.edgeFinset.card = 49 := by
    by_contra h
    exact e fun k => False.elim (h k)
  have rows := sizes edges
  have cap (x : V) := (column x).2
  let C (x : V) := univ.filter (fun i => x ∈ M i)
  have total : ∑ x, (C x).card = 42 := by
    calc
      _ = ∑ x : V, ∑ i : I, (if x ∈ M i then 1 else 0 : ℕ) := by simp [C]
      _ = ∑ i, (M i).card := by rw [sum_comm]; simp
      _ = 42 := by simp [rows,num]
  have exactCol (x : V) : (C x).card + D.degree x = 7 := by
    by_contra h
    have low : (∑ w, ((C w).card + D.degree w)) < ∑ _w : V, (7 : ℕ) :=
      sum_lt_sum (fun w _ => cap w) ⟨x,mem_univ _,lt_of_le_of_ne (cap x) h⟩
    rw [sum_add_distrib,total,D.sum_degrees_eq_twice_card_edges,edges,sum_const,card_univ,order] at low
    norm_num at low

  by_contra no
  apply realize D y M order num tri free dy rows (fun i => (maximal i).1) exactCol
  · intro J S st miss
    by_contra! high
    exact no ⟨J,S,st,miss,high⟩
  intro W fw dw G inst n ht hi reg v w pair sx _ _
  exact switch_root ht hi reg (common_at_most_four density17 n G ht hi reg)
    (single_gap solve n ht hi reg) v w pair sx

theorem equivalence : SplitThree ↔ H2 := by
  refine ⟨fun s => exact_extension.mp (lower_regular s),?_⟩
  intro h V I fv dv fi di D dec y M order num tri free lb ub dy mn mx seed maximal sizes column
  exact exact_extension.mpr h V I D y M order num tri free lb ub dy mn mx
    ⟨seed.1,seed.2.1,seed.2.2.1,seed.2.2.2.1⟩ maximal sizes column

theorem remaining_split (d3 : SplitThree) (d4 : SmallCase) :
    classicalRamsey 3 8 = 28 := remaining (lower_regular d3) d4

#print axioms lower_regular
#print axioms equivalence
#print axioms remaining_split
end NextRoot
