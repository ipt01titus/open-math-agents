import Private28

/-! Extend the degree-two argument to retain the order bound on common
non-neighbours. Based on TwoContacts.Kernel.three_private. -/
open Finset SimpleGraph RamseyNumbers RamseyCensus
open OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2
namespace CleanRoot
theorem separate_neighbors {W : Type} [Fintype W] [DecidableEq W]
    (order : Fintype.card W = 28) {G : SimpleGraph W} [DecidableRel G.Adj]
    (ht : G.CliqueFree 3) (hi : Gᶜ.CliqueFree 8)
    (v w : W) (pair : Gᶜ.Adj v w) :
    3 ≤ (G.neighborFinset w \ G.neighborFinset v).card ∧
      9 ≤ (G.neighborFinset w \ G.neighborFinset v).card + G.degree v := by
  classical
  let N := G.neighborFinset v
  let B := Gᶜ.neighborFinset v
  let D := G.induce (B : Set W)
  let A (i : N) := (univ : Finset B).filter fun x => G.Adj i.val x.val
  let y : B := ⟨w,(Gᶜ.mem_neighborFinset ..).mpr pair⟩
  have cap : G.degree v ≤ 7 := by
    by_contra! h
    exact hi.mono h (G.neighborFinset v) ⟨by
      rw [coe_neighborFinset,isClique_compl]
      exact G.isIndepSet_neighborSet_of_triangleFree ht v,rfl⟩
  have balance : Fintype.card B = 27 - G.degree v := by
    rw [Fintype.card_coe]
    change Gᶜ.degree v = _
    rw [G.degree_compl, order]
  have bal : Fintype.card ↥(B : Set W) = 27 - G.degree v := balance
  obtain ⟨tri,free,rows,lim⟩ := neighborhood_data G v ht hi
  have low : 3 ≤ D.degree y := by
    by_cases h : G.degree v = 7
    · exact TwoContacts.Kernel.row_degree D y A (by rw [bal, h]) ((Fintype.card_coe N).trans h) tri free rows lim
    · have sm := nonneighbors_lt eighteen_works D tri free y
      rw [degree_compl,bal] at sm
      omega
  let inc : B ↪ W := Function.Embedding.subtype _
  have sub : (D.neighborFinset y).map inc ⊆ G.neighborFinset w \ G.neighborFinset v := by
    intro x hx
    obtain ⟨i,hi',rfl⟩ := mem_map.mp hx
    refine mem_sdiff.mpr ⟨(G.mem_neighborFinset ..).mpr ((D.mem_neighborFinset ..).mp hi'),?_⟩
    exact fun h => ((Gᶜ.mem_neighborFinset ..).mp i.property).2 ((G.mem_neighborFinset ..).mp h)
  have hb := card_le_card sub
  rw [card_map] at hb
  have sm := nonneighbors_lt eighteen_works D tri free y
  rw [degree_compl,bal] at sm
  rw [card_neighborFinset_eq_degree] at hb
  exact ⟨low.trans hb,by omega⟩


#print axioms separate_neighbors
end CleanRoot
