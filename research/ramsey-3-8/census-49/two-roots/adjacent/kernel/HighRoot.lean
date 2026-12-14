import EqualDebt

/-! A first root with full rows as soon as the core has at least 48 edges. -/
open Finset SimpleGraph RamseyNumbers
open OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2
namespace RootCount

variable (G : SimpleGraph W) [DecidableRel G.Adj]

theorem dense (ht : G.CliqueFree 3) (hi : Gᶜ.CliqueFree 8)
    (all : ∀ v, G.degree v = 7 → 48 ≤ rest G v) :
    97 ≤ G.edgeFinset.card ∧ ∃ v, G.degree v = 7 ∧
      (∀ w ∈ G.neighborFinset v, G.degree w = 7) ∧ rest G v + 49 = G.edgeFinset.card := by
  have cap (v : W) : G.degree v ≤ 7 := Nat.le_of_lt_succ (degree_lt G ht hi v)
  have upper : G.edgeFinset.card ≤ 98 := by
    have h := sum_le_sum (s:=univ) (fun v _ => cap v)
    rw [G.sum_degrees_eq_twice_card_edges,sum_const,card_univ,Fintype.card_fin] at h
    norm_num at h
    omega
  let k := 98 - G.edgeFinset.card
  have e : G.edgeFinset.card + k = 98 := by unfold k; omega
  obtain ⟨a,b,c,d⟩ := bounds G ht hi k e all
  have ind (p : ℕ) : ∑ v, (if G.degree v = 7 then p else 0) = p*(high G).card := by
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    simp [high,mul_comm]
  have tot (p : ℕ) (hp : p+1 ≤ k) : p*(high G).card ≤ ∑ v, load G v := by
    rw [← ind]
    exact sum_le_sum (fun v _ => d p hp v)
  have small : k ≤ 1 := by
    rcases count _ _ _ a b c tot with h | ⟨h,f,t⟩ | ⟨h,f,t⟩
    · exact h
    · exact False.elim (exceptional G ht hi k 1 e (by omega) (Or.inl ⟨h,rfl⟩)
        (d 1 (by omega)) (by omega))
    · exact False.elim (exceptional G ht hi k 6 e (by omega) (Or.inr h)
        (d 6 (by omega)) (by omega))
  have zero : ∃ v, G.degree v = 7 ∧ load G v = 0 := by
    by_contra! h
    have pos (v : W) : (if G.degree v = 7 then 1 else 0 : ℕ) ≤ load G v := by
      split
      next eq => have := h v eq; omega
      exact Nat.zero_le _
    have s := sum_le_sum (s:=univ) (fun v _ => pos v)
    rw [ind] at s
    omega
  obtain ⟨v,dv,z⟩ := zero
  refine ⟨by omega,v,dv,?_,?_⟩
  · intro w hw
    have h : debt G w ≤ load G v := single_le_sum (f:=debt G) (fun _ _ => Nat.zero_le _) hw
    unfold debt at h
    have := cap w
    omega
  · have h := balance G ht hi v
    rw [dv,z] at h
    omega

theorem select (ht : G.CliqueFree 3) (hi : Gᶜ.CliqueFree 8) :
    ∃ v, G.degree v = 7 ∧ 42 ≤ rest G v ∧ rest G v ≤ 49 ∧
      (48 ≤ rest G v → (∀ w ∈ G.neighborFinset v, G.degree w = 7) ∧
        rest G v + 49 = G.edgeFinset.card) ∧
      (rest G v = 49 → ∀ w, G.degree w = 7) := by
  have lb (v : W) (h : G.degree v = 7) : 42 ≤ rest G v := by
    obtain ⟨K,dec,tri,free,sub⟩ := extract_anti (m:=20) G ht hi v
      (by rw [G.degree_compl,Fintype.card_fin]; omega)
    exact (@density 20 (Or.inl rfl) K dec tri free).trans sub
  by_cases all : ∀ v, G.degree v = 7 → 48 ≤ rest G v
  · obtain ⟨_,v,dv,rows,eq⟩ := dense G ht hi all
    have cap (w : W) : G.degree w ≤ 7 := Nat.le_of_lt_succ (degree_lt G ht hi w)
    have tot : (∑ _ : W, (7:ℕ)) = 196 := by simp [W]
    have s := sum_le_sum (s:=univ) (fun w _ => cap w)
    rw [G.sum_degrees_eq_twice_card_edges,tot] at s
    refine ⟨v,dv,lb v dv,by omega,fun _ => ⟨rows,eq⟩,?_⟩
    intro h w
    by_contra ne
    have bad := sum_lt_sum (s:=univ) (fun u _ => cap u) ⟨w,mem_univ _,lt_of_le_of_ne (cap w) ne⟩
    rw [G.sum_degrees_eq_twice_card_edges,tot] at bad
    omega
  push Not at all
  obtain ⟨v,dv,lt⟩ := all
  exact ⟨v,dv,lb v dv,by omega,fun h => False.elim (by omega),fun h => False.elim (by omega)⟩

#print axioms dense
#print axioms select
end RootCount
