import Deficit

/-! Exclude the two equality cases by the independent-set bound. -/
open Finset SimpleGraph RamseyNumbers
open OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2
namespace RootCount

variable (G : SimpleGraph W) [DecidableRel G.Adj]

theorem exact_low (ht : G.CliqueFree 3) (hi : Gᶜ.CliqueFree 8)
    (k : ℕ) (edges : G.edgeFinset.card + k = 98) (full : (high G).card + 2*k = 28)
    (v : W) (hv : G.degree v ≠ 7) : G.degree v = 6 := by
  have le (w : W) : G.degree w ≤ (if G.degree w = 7 then 1 else 0 : ℕ) + 6 := by
    have := degree_lt G ht hi w
    split <;> omega
  have ind : ∑ w, (if G.degree w = 7 then 1 else 0 : ℕ) = (high G).card := by simp [high]
  have eq : G.degree v = (if G.degree v = 7 then 1 else 0 : ℕ) + 6 := by
    by_contra h
    have bad := sum_lt_sum (s:=univ) (fun w _ => le w) ⟨v,mem_univ _,lt_of_le_of_ne (le v) h⟩
    rw [G.sum_degrees_eq_twice_card_edges,sum_add_distrib,ind,sum_const,
      card_univ,Fintype.card_fin] at bad
    norm_num at bad
    omega
  simpa [hv] using eq

theorem separated (ht : G.CliqueFree 3) (hi : Gᶜ.CliqueFree 8)
    (L : Finset W) (size : 4 ≤ L.card)
    (deg : ∀ v ∈ L, G.degree v = 6) (st : Gᶜ.IsClique L)
    (one : ∀ w, load G w ≤ 1) : False := by
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < L.card by omega)
  obtain ⟨y,hy,yx⟩ := Finset.exists_mem_ne (s:=L) (by omega) x
  obtain ⟨z,hz,zy⟩ := Finset.exists_mem_ne (s:=L.erase x) (by rw [card_erase_of_mem hx]; omega) y
  obtain ⟨zx,hz⟩ := mem_erase.mp hz
  have block (u : W) (hu : u ∈ L) (ux : u ≠ x) (w : W) (hw : w ∈ G.neighborFinset x) :
      Gᶜ.Adj u w := by
    have xw := (G.mem_neighborFinset ..).mp hw
    refine ⟨fun eq => (st hx hu ux.symm).2 (eq.symm ▸ xw),?_⟩
    intro uw
    have sub : ({u,x} : Finset W) ⊆ G.neighborFinset w := by
      intro a ha
      rw [G.mem_neighborFinset]
      rcases mem_insert.mp ha with rfl | h
      · exact uw.symm
      rw [mem_singleton.mp h]
      exact xw.symm
    have h : (∑ a ∈ ({u,x} : Finset W), debt G a) ≤ load G w :=
      sum_le_sum_of_subset sub
    have bad := h.trans (one w)
    simp [ux,debt,deg u hu,deg x hx] at bad
  have nb : Gᶜ.IsNClique 6 (G.neighborFinset x) := by
    refine ⟨?_,(G.card_neighborFinset_eq_degree x).trans (deg x hx)⟩
    rw [coe_neighborFinset,isClique_compl]
    exact G.isIndepSet_neighborSet_of_triangleFree ht x
  apply hi _ ((nb.insert (a:=y) (block y hy yx)).insert (a:=z) ?_)
  intro w hw
  rcases mem_insert.mp hw with rfl | h
  · exact st hz hy zy
  exact block z hz zx w h

theorem exceptional (ht : G.CliqueFree 3) (hi : Gᶜ.CliqueFree 8)
    (k p : ℕ) (edges : G.edgeFinset.card + k = 98)
    (full : (high G).card + 2*k = 28) (cases : k = 2 ∧ p = 1 ∨ k = 7)
    (lb : ∀ v, (if G.degree v = 7 then p else 0) ≤ load G v)
    (eq : ∑ v, load G v = p*(high G).card) : False := by
  have hsum : ∑ v, (if G.degree v = 7 then p else 0) = p*(high G).card := by
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    simp [high,mul_comm]
  have exactL (v : W) : (if G.degree v = 7 then p else 0) = load G v := by
    by_contra h
    have bad := sum_lt_sum (s:=univ) (fun w _ => lb w) ⟨v,mem_univ _,lt_of_le_of_ne (lb v) h⟩
    omega
  let L := univ \ high G
  have size : L.card = 2*k := by
    unfold L
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]; omega
  have low (v : W) (hv : v ∈ L) : G.degree v ≠ 7 := by simpa [L,high] using hv
  have deg (v : W) (hv : v ∈ L) := exact_low G ht hi k edges full v (low v hv)
  have st : Gᶜ.IsClique L := by
    intro x hx y hy ne
    refine ⟨ne,fun e => ?_⟩
    have h : debt G y ≤ load G x := single_le_sum (f:=debt G) (fun _ _ => Nat.zero_le _)
      ((G.mem_neighborFinset ..).mpr e)
    rw [← exactL x,if_neg (low x hx)] at h
    simp [debt,deg y hy] at h
  rcases cases with ⟨hk,rfl⟩ | h
  · apply separated G ht hi L (by omega) deg st
    intro w
    rw [← exactL]
    split <;> decide
  exact hi.mono (show 8 ≤ L.card by omega) L ⟨st,rfl⟩
#print axioms exceptional
end RootCount
