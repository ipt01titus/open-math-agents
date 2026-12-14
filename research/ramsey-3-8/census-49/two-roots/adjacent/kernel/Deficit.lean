import Parent

/-! The only possible equality cases when every degree-seven root costs at least 48. -/
open Finset SimpleGraph RamseyNumbers
open OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2
namespace RootCount

theorem count (k f t : ℕ) (a : 28 ≤ f + 2*k) (b : 2*k ≤ f)
    (c : t ≤ 12*k) (d : ∀ p : ℕ, p+1 ≤ k → p*f ≤ t) :
    k ≤ 1 ∨ (k = 2 ∧ f = 24 ∧ t = 24) ∨ (k = 7 ∧ f = 14 ∧ t = 84) := by
  have bound : k ≤ 7 := by
    by_contra! h
    have := d 7 h
    omega
  interval_cases k
  · omega
  · omega
  · have := d 1 (by decide)
    omega
  · have := d 2 (by decide)
    omega
  · have := d 3 (by decide)
    omega
  · have := d 4 (by decide)
    omega
  · have := d 5 (by decide)
    omega
  · have := d 6 (by decide)
    omega

abbrev W := Fin 28
variable (G : SimpleGraph W) [DecidableRel G.Adj]

def debt (v : W) := 7 - G.degree v
def load (v : W) := ∑ w ∈ G.neighborFinset v, debt G w
def high := univ.filter (fun v => G.degree v = 7)
def rest (v : W) := (G.induce ((Gᶜ.neighborFinset v : Finset W) : Set W)).edgeFinset.card

theorem balance (ht : G.CliqueFree 3) (hi : Gᶜ.CliqueFree 8)
    (v : W) : rest G v + 7 * G.degree v = G.edgeFinset.card + load G v := by
  have add : ∀ w, G.degree w + debt G w = 7 := by
    intro w
    have := degree_lt G ht hi w
    unfold debt
    omega
  have s : ∑ w ∈ G.neighborFinset v, (G.degree w + debt G w) = 7 * G.degree v := by
    simp [add,mul_comm]
  rw [sum_add_distrib] at s
  have e : rest G v + (∑ w ∈ G.neighborFinset v, G.degree w) = G.edgeFinset.card :=
    removed_eq G ht v
  unfold load
  omega

theorem loadSum : ∑ v, load G v = ∑ w, G.degree w * debt G w := by
  unfold load
  simp only [SimpleGraph.neighborFinset_eq_filter,sum_filter]
  rw [sum_comm]
  apply Finset.sum_congr rfl
  intro w _
  calc
    _ = ∑ v ∈ univ.filter (G.Adj w), debt G w := by
      rw [sum_filter]
      simp only [G.adj_comm]
    _ = G.degree w * debt G w := by
      rw [← G.neighborFinset_eq_filter,sum_const,G.card_neighborFinset_eq_degree,nsmul_eq_mul]
      norm_cast

theorem bounds (ht : G.CliqueFree 3) (hi : Gᶜ.CliqueFree 8)
    (k : ℕ) (edges : G.edgeFinset.card + k = 98)
    (all : ∀ v, G.degree v = 7 → 48 ≤ rest G v) :
    28 ≤ (high G).card + 2*k ∧ 2*k ≤ (high G).card ∧
    ∑ v, load G v ≤ 12*k ∧
    (∀ p : ℕ, p+1 ≤ k → ∀ v, (if G.degree v = 7 then p else 0) ≤ load G v) := by
  have cap (v : W) : G.degree v ≤ 7 := Nat.le_of_lt_succ (degree_lt G ht hi v)
  have ind : ∑ v, (if G.degree v = 7 then 1 else 0 : ℕ) = (high G).card := by
    simp [high]
  have lw (v : W) (h : G.degree v ≠ 7) : 49 ≤ rest G v := by
    have := cap v
    obtain ⟨K,dec,tri,free,sub⟩ := extract_anti (m:=21) G ht hi v
      (by rw [G.degree_compl,Fintype.card_fin]; omega)
    exact (@density 21 (Or.inr rfl) K dec tri free).trans sub
  have eq : ∑ v, rest G v + ∑ v, G.degree v ^ 2 = 28 * G.edgeFinset.card := by
    have point (v : W) : rest G v + (∑ w ∈ G.neighborFinset v, G.degree w) =
        G.edgeFinset.card := removed_eq G ht v
    rw [← sum_neighbor_degrees,← sum_add_distrib]
    simp only [point,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id]
  refine ⟨?_,?_,?_,?_⟩
  · have h := sum_le_sum (s:=univ) (fun v _ =>
      (show G.degree v ≤ (if G.degree v = 7 then 1 else 0 : ℕ) + 6 by
        have := cap v
        split <;> omega))
    rw [G.sum_degrees_eq_twice_card_edges,sum_add_distrib,ind,sum_const,card_univ,
      Fintype.card_fin] at h
    norm_num at h
    omega
  · have ar (r : ℕ) (l : r ≤ 6) : 13*r+7 ≤ 49+r^2 := by interval_cases r <;> decide
    have point (v : W) : 13*G.degree v+7 ≤ rest G v + G.degree v ^ 2 +
        (if G.degree v = 7 then 1 else 0 : ℕ) := by
      split
      next h => rw [h]; have := all v h; omega
      next h =>
        have := cap v
        have := ar (G.degree v) (by omega)
        have := lw v h
        omega
    have h := sum_le_sum (s:=univ) (fun v _ => point v)
    rw [sum_add_distrib,← Finset.mul_sum,G.sum_degrees_eq_twice_card_edges,sum_const,
      card_univ,Fintype.card_fin,sum_add_distrib,ind,sum_add_distrib,eq] at h
    norm_num at h
    omega
  · have ar (r : ℕ) (l : r ≤ 7) : r*(7-r) + 6*r ≤ 42 := by interval_cases r <;> decide
    have h := sum_le_sum (s:=univ) (fun v _ => ar _ (cap v))
    rw [sum_add_distrib,← Finset.mul_sum,G.sum_degrees_eq_twice_card_edges,
      sum_const,card_univ,Fintype.card_fin] at h
    norm_num at h
    rw [loadSum]
    unfold debt
    omega
  · intro p hp v
    split
    next h =>
      have a := all v h
      have b := balance G ht hi v
      rw [h] at b
      omega
    exact Nat.zero_le _
#print axioms bounds
end RootCount
