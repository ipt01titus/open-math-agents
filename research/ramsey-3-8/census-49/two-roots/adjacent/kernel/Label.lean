import PairHints

/-! Transfer a certified triple from the kernel catalogue to any labelling. -/
namespace LastPair
open Finset SimpleGraph RamseyCensus Sixteen


variable {U : Type} [Fintype U] [DecidableEq U] {K : SimpleGraph U} [DecidableRel K.Adj]
    {g : Code} {e : V ≃ U}

omit [DecidableEq U] in
lemma degree_eq (rep : ∀ i j, K.Adj (e i) (e j) ↔ edge g i j = true) (i : V) :
    deg g i = K.degree (e i) := by
  classical
  unfold deg
  rw [← card_neighborFinset_eq_degree,neighborFinset_eq_filter]
  have ct := Finset.sum_boole (R:=Nat) (K.Adj (e i)) (univ : Finset U)
  rw [Nat.cast_id] at ct
  rw [← ct, ← Equiv.sum_comp e (fun w => if K.Adj (e i) w then (1 : Nat) else 0)]
  simp only [rep]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 900000 in
lemma label (check : Window Check 0 low.size) (n : Fintype.card U = 16)
    (tri : K.CliqueFree 3) (free : Kᶜ.CliqueFree 6) (edges : K.edgeFinset.card = 36)
    (X : Finset U) (sx : X.card = 2) (dx : ∀ x ∈ X, K.degree x = 3)
    (stable : Kᶜ.IsClique X) :
    ∃ (g : Code) (e : V ≃ U) (i j : V) (f : Fin 3 → V),
      (∀ u v, K.Adj (e u) (e v) ↔ edge g u v = true) ∧
      (∀ u, e u ∈ X ↔ u = i ∨ u = j) ∧ passes g i j f := by
  classical
  let p := (Fintype.equivFinOfCardEq n).symm
  let G := K.comap p
  let inc : G ↪g K := SimpleGraph.Embedding.comap p.toEmbedding K
  have gt := SimpleGraph.CliqueFree.comap inc.isContained tri
  have gf := SimpleGraph.CliqueFree.comap (SimpleGraph.Embedding.complEquiv inc).isContained free
  have ec : G.edgeFinset.card ≤ 37 := by
    have h := Fintype.card_le_of_embedding inc.toCopy.mapEdgeSet
    rw [G.card_edgeSet,K.card_edgeSet] at h
    omega
  have cov : Covered G low := by
    rcases Sixteen.split G gt gf ec with a|b|c
    · exact migrate (G:=G) (src:=rc3_2) (xs:=low) (targets:=tab2) ec a all2
    · exact migrate (G:=G) (src:=rc4_3) (xs:=low) (targets:=tab3) ec b all3
    obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < X.card by omega)
    have lb : 4 ≤ K.degree x := (c.1 (p.symm x)).trans (by
      change G.degree (p.symm x) ≤ K.degree x
      rw [← card_neighborFinset_eq_degree,← card_neighborFinset_eq_degree]
      have sub : (G.neighborFinset (p.symm x)).map p.toEmbedding ⊆ K.neighborFinset x := by
        intro z hz
        obtain ⟨i,hi,rfl⟩ := mem_map.mp hz
        have h : K.Adj (p (p.symm x)) (p i) := (G.mem_neighborFinset ..).mp hi
        exact (K.mem_neighborFinset ..).mpr (by simpa using h)
      simpa using card_le_card sub)
    exact False.elim (by have := dx x hx; omega)
  obtain ⟨k,q,rep⟩ := cov
  let e := q.trans p
  let g := low[k]
  have h : ∀ i j, K.Adj (e i) (e j) ↔ edge g i j = true := rep
  have vol : volume g = 72 := by
    change (∑ i : V, deg g i) = 72
    simp_rw [degree_eq h]
    rw [Equiv.sum_comp e (fun x => K.degree x),K.sum_degrees_eq_twice_card_edges,edges]
  have cert := check k (Nat.zero_le _) (by simp)
  unfold Check at cert
  rw [Array.getElem?_eq_getElem k.isLt,Option.getD_some] at cert
  have ex : ∃ i j : V, i < j ∧ e i ∈ X ∧ e j ∈ X := by
    obtain ⟨x,hx,y,hy,ne⟩ := Finset.one_lt_card.mp (show 1 < X.card by omega)
    obtain ⟨i,rfl⟩ := e.surjective x
    obtain ⟨j,rfl⟩ := e.surjective y
    rcases lt_or_gt_of_ne (show i ≠ j from fun h => ne (congrArg e h)) with l|r
    · exact ⟨i,j,l,hx,hy⟩
    exact ⟨j,i,r,hy,hx⟩
  obtain ⟨i,j,lt,hi,hj⟩ := ex
  have different := e.injective.ne lt.ne
  have no : edge g i j = false := Bool.eq_false_iff.mpr (fun a => (stable hi hj different).2 ((h i j).mpr a))
  have ok := cert vol i ((degree_eq h i).trans (dx _ hi)) j lt ((degree_eq h j).trans (dx _ hj)) no
  refine ⟨g,e,i,j,_,h,?_,ok⟩
  have eq : ({e i,e j} : Finset U) = X := eq_of_subset_of_card_le
    (insert_subset_iff.mpr ⟨hi,singleton_subset_iff.mpr hj⟩) (by simp [sx,different])
  intro u
  rw [← eq]
  simp

#print axioms label
end LastPair
