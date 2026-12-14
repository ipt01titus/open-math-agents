import Rebuild
import Improved

/-! Tightening the standalone degree-three extension problem. -/
open Finset SimpleGraph RamseyNumbers
open OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2
namespace NextRoot

theorem tighten (solve : TightThree) (forty : Forty) : H2 := by
  intro V I fv dv fi di D dec y M order num tri free lb ub dy mn mx seed maximal sizes column
  classical
  let B := Dᶜ.neighborFinset y
  let K := D.induce (B : Set V)
  by_cases e : K.edgeFinset.card ≤ 36
  · exact solve V I D y M order num tri free lb ub dy mn mx
      ⟨seed.1,seed.2.1,seed.2.2.1,e⟩ maximal sizes column
  have cut : K.edgeFinset.card + (∑ z ∈ D.neighborFinset y, D.degree z) =
      D.edgeFinset.card := removed_eq D tri y
  have edges : D.edgeFinset.card = 49 := by
    by_contra bad
    have h : ∃ x, D.Adj y x ∧ D.degree x = 3 := by
      by_contra! none
      have point (a : V) (ha : a ∈ D.neighborFinset y) : 4 ≤ D.degree a := by
        have := mn a
        have := none a ((D.mem_neighborFinset ..).mp ha)
        omega
      have t := sum_le_sum point
      rw [sum_const,card_neighborFinset_eq_degree,dy] at t
      norm_num at t
      omega
    obtain ⟨x,yx,dx⟩ := h
    have rank := mx x (dx.trans dy.symm)
    exact adjacent D tri free y x dy dx yx (by omega) seed.1 seed.2.1 seed.2.2.1 (Nat.lt_of_not_ge e)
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
  apply reconstruct forty D y M order num tri free dy rows (fun i => (maximal i).1) exactCol _ (by omega)
  intro J S stable miss
  by_contra! high
  exact no ⟨J,S,stable,miss,high⟩

#print axioms tighten
end NextRoot
