import LocalBlock

/-! Transfer a weight bound to cross edges for any pair using at most
one unit of the neighbourhood deficit. -/
open Finset SimpleGraph RamseyNumbers NextRoot RootCount
open OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2
namespace CleanRoot
variable {G : SimpleGraph W} [DecidableRel G.Adj]

theorem anti (ht : G.CliqueFree 3) {v y : W} (ne : v ≠ y)
    (dv : G.degree v = 7) (h : (priv G v y).card = 3) : Gᶜ.Adj v y := by
  refine ⟨ne,fun e => ?_⟩
  have t := cut (G:=G) v y
  rw [adj0 ht e] at t
  omega

theorem swap_size {v y : W} (eq : G.degree v = G.degree y) :
    (priv G v y).card = (priv G y v).card := by
  have a := cut (G:=G) v y
  have b := cut (G:=G) y v
  rw [symmC] at b
  omega

theorem load_zero {v : W} (h : ∀ a ∈ N G v, G.degree a = 7) : load G v = 0 := by
  exact sum_eq_zero fun i hi => by simp [debt,h i hi]

theorem clean_of_zero (ht : G.CliqueFree 3) (hi : Gᶜ.CliqueFree 8) {v : W}
    (dv : G.degree v = 7) (z : load G v = 0) : clean G v := by
  refine ⟨dv,?_⟩
  intro a ha
  have h : debt G a ≤ load G v := single_le_sum (f:=debt G) (fun _ _ => Nat.zero_le _) ha
  unfold debt at h
  have := deg7 ht hi a
  omega

theorem sum_col (ht : G.CliqueFree 3) (hi : Gᶜ.CliqueFree 8) (v y : W) :
    (∑ z ∈ priv G y v, (7 - c G z v)) =
    (∑ z ∈ priv G y v, (priv G z v).card) + ∑ z ∈ priv G y v, debt G z := by
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro z _
  have := cut (G:=G) z v
  have := deg7 ht hi z
  unfold debt
  omega

theorem directed (ht : G.CliqueFree 3) (hi : Gᶜ.CliqueFree 8) {v y : W}
    (ne : v ≠ y) (dv : clean G v) (dy : G.degree y = 7) {k : ℕ}
    (li : Light G k) (cheap : k + load G y ≤ 13) : Near G v y := by
  intro sx
  have sy := (swap_size (dv.1.trans dy.symm)).symm.trans sx
  let X := priv G v y
  let Y := priv G y v
  let S (z : W) := N G z ∩ N G v
  let d (z : W) := 7 - c G z v
  have cost : (∑ z ∈ Y, d z) ≤ 13 := by
    have l := li v dv y (anti ht ne dv.1 sx) sy
    have m : ∑ z ∈ priv G y v, debt G z ≤ load G y :=
      Finset.sum_le_sum_of_subset (show priv G y v ⊆ N G y from sdiff_subset)
    unfold d Y
    rw [sum_col ht hi]
    omega
  have sum (z : W) : d z + (S z).card = 7 := by
    apply Nat.sub_add_cancel
    have := cut (G:=G) z v
    have := deg7 ht hi z
    omega
  by_cases miss : ∃ a ∈ X, ∃ b ∈ Y, ¬ G.Adj a b
  · obtain ⟨a,ha,b,hb,m⟩ := miss
    have abs : a ∉ S b := fun u => m ((G.mem_neighborFinset ..).mp (mem_inter.mp u).1).symm
    refine ⟨a,ha,b,hb,?_⟩
    intro i h j hj e
    have absent : i ∉ S j := fun u => e ((G.mem_neighborFinset ..).mp (mem_inter.mp u).1).symm
    exact unique_hole X Y S d sx sy sum (fun _ u => subcol ht u)
      cost ha hb abs h hj absent
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < X.card from sx.symm ▸ (by decide : 0 < 3))
  obtain ⟨b,hb⟩ := card_pos.mp (show 0 < Y.card from sy.symm ▸ (by decide : 0 < 3))
  exact ⟨a,ha,b,hb,fun i h j hj e => False.elim (miss ⟨i,h,j,hj,e⟩)⟩

theorem near_of_budget (ht : G.CliqueFree 3) (hi : Gᶜ.CliqueFree 8)
    {k : ℕ} (li : Light G k) {p q : W} (ne : p ≠ q)
    (dp : G.degree p = 7) (dq : G.degree q = 7)
    (cost : load G p + load G q ≤ 1) (budget : k + load G p + load G q ≤ 13) :
    Near G p q := by
  by_cases h : load G p = 0
  · exact directed ht hi ne (clean_of_zero ht hi dp h) dq li (by omega)
  intro s
  obtain ⟨a,ha,b,hb,t⟩ := directed ht hi ne.symm (clean_of_zero ht hi dq (by omega)) dp li
    (by omega) ((swap_size (dq.trans dp.symm)).trans s)
  exact ⟨b,hb,a,ha,fun i h j u e => (t j u i h (fun f => e f.symm)).symm⟩

#print axioms near_of_budget
end CleanRoot
