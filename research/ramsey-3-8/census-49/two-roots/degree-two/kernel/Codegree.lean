import Final

/-!
For every ordered pair of nonadjacent vertices in a hypothetical
counterexample on 28 vertices, the second has at least three neighbours
outside the neighbourhood of the first. No regularity is assumed.
-/
namespace TwoContacts.Kernel
open SimpleGraph Finset RamseyCensus
open OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2

theorem row_degree {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
    (D : SimpleGraph V) [DecidableRel D.Adj] (y : V) (M : I → Finset V)
    (n : Fintype.card V = 20) (num : Fintype.card I = 7)
    (tri : D.CliqueFree 3) (free : Dᶜ.CliqueFree 7)
    (ind : ∀ i, Dᶜ.IsClique (M i)) (lim : Limit D M) : 3 ≤ D.degree y := by
  classical
  by_contra! h
  have sm := nonneighbors_lt eighteen_works D tri free y
  rw [degree_compl,n] at sm
  have deg : D.degree y = 2 := by omega
  let B := Dᶜ.neighborFinset y
  let K := D.induce (B : Set V)
  have size : B.card = 17 := by
    change Dᶜ.degree y = _
    rw [degree_compl,n,deg]
  let f : B ↪ V := Function.Embedding.subtype _
  let incl : K ↪g D := SimpleGraph.Embedding.comap f D
  have kt : K.CliqueFree 3 := tri.comap incl.isContained
  have kf : Kᶜ.CliqueFree 6 := by
    intro S h
    have lifted : Dᶜ.IsNClique 6 (S.map f) := by
      refine ⟨?_,(card_map _).trans h.2⟩
      intro a ha b hb ne
      obtain ⟨i,hi,rfl⟩ := mem_map.mp ha
      obtain ⟨j,hj,rfl⟩ := mem_map.mp hb
      exact ⟨ne,(h.1 hi hj (fun e => ne (congrArg f e))).2⟩
    apply free _ (lifted.insert (a:=y) ?_)
    intro z hz
    obtain ⟨i,_,rfl⟩ := mem_map.mp hz
    exact (Dᶜ.mem_neighborFinset ..).mp i.property
  have complete := RamseyCensus.complete6_17
  have cert := certificate_of_coverage coverage
  let f := (Fintype.equivFinOfCardEq ((Fintype.card_coe B).trans size)).symm
  let G := K.comap f
  let inc : G ↪g K := SimpleGraph.Embedding.comap f.toEmbedding K
  have gt := CliqueFree.comap inc.isContained kt
  have gf := CliqueFree.comap (SimpleGraph.Embedding.complEquiv inc).isContained kf
  obtain ⟨j,p,eq⟩ := complete G gt gf
  let e : X ↪ V := (p.toEmbedding.trans f.toEmbedding).trans (Function.Embedding.subtype (· ∈ B))
  have lab : Labels D e seven[j] := fun i k => eq i k
  have base (i : X) : Dᶜ.Adj y (e i) := (Dᶜ.mem_neighborFinset ..).mp (f (p i)).property
  have two : (D.neighborFinset y).card = 2 := deg
  obtain ⟨a,b,ab,ns⟩ := card_eq_two.mp two
  have ha : D.Adj y a := (D.mem_neighborFinset ..).mp (by simp [ns])
  have hb : D.Adj y b := (D.mem_neighborFinset ..).mp (by simp [ns])
  exact exclude ha hb ab lab base lim tri free ind
    (Fintype.equivFinOfCardEq num).symm (cert j)


theorem three_private {G : SimpleGraph (Fin 28)} [DecidableRel G.Adj]
    (ht : G.CliqueFree 3) (hi : Gᶜ.CliqueFree 8)
    (v w : Fin 28) (pair : Gᶜ.Adj v w) :
    3 ≤ (G.neighborFinset w \ G.neighborFinset v).card := by
  classical
  let N := G.neighborFinset v
  let B := Gᶜ.neighborFinset v
  let D := G.induce (B : Set (Fin 28))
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
    rw [G.degree_compl, Fintype.card_fin]
  have bal : Fintype.card ↥(B : Set (Fin 28)) = 27 - G.degree v := balance
  obtain ⟨tri,free,rows,lim⟩ := neighborhood_data G v ht hi
  have low : 3 ≤ D.degree y := by
    by_cases h : G.degree v = 7
    · exact row_degree D y A (by rw [bal, h]) ((Fintype.card_coe N).trans h) tri free rows lim
    · have sm := nonneighbors_lt eighteen_works D tri free y
      rw [degree_compl,bal] at sm
      omega
  let inc : B ↪ Fin 28 := Function.Embedding.subtype _
  have sub : (D.neighborFinset y).map inc ⊆ G.neighborFinset w \ G.neighborFinset v := by
    intro x hx
    obtain ⟨i,hi',rfl⟩ := mem_map.mp hx
    refine mem_sdiff.mpr ⟨(G.mem_neighborFinset ..).mpr ((D.mem_neighborFinset ..).mp hi'),?_⟩
    exact fun h => ((Gᶜ.mem_neighborFinset ..).mp i.property).2 ((G.mem_neighborFinset ..).mp h)
  have hb := card_le_card sub
  rw [card_map] at hb
  exact low.trans hb

theorem codegree_bound {G : SimpleGraph (Fin 28)} [DecidableRel G.Adj]
    (ht : G.CliqueFree 3) (hi : Gᶜ.CliqueFree 8)
    (v w : Fin 28) (pair : Gᶜ.Adj v w) :
    (G.neighborFinset v ∩ G.neighborFinset w).card + 3 ≤ min (G.degree v) (G.degree w) := by
  have one := three_private ht hi v w pair
  have two := three_private ht hi w v pair.symm
  have a := card_sdiff_add_card_inter (G.neighborFinset v) (G.neighborFinset w)
  have b := card_sdiff_add_card_inter (G.neighborFinset w) (G.neighborFinset v)
  rw [inter_comm] at b
  rw [card_neighborFinset_eq_degree] at a b
  omega

theorem four_forces_seven {G : SimpleGraph (Fin 28)} [DecidableRel G.Adj]
    (ht : G.CliqueFree 3) (hi : Gᶜ.CliqueFree 8)
    (v w : Fin 28) (pair : Gᶜ.Adj v w)
    (four : 4 ≤ (G.neighborFinset v ∩ G.neighborFinset w).card) :
    G.degree v = 7 ∧ G.degree w = 7 ∧ (G.neighborFinset v ∩ G.neighborFinset w).card = 4 := by
  have cap (u : Fin 28) : G.degree u ≤ 7 := by
    by_contra! h
    exact hi.mono h (G.neighborFinset u) ⟨by
      rw [coe_neighborFinset,isClique_compl]
      exact G.isIndepSet_neighborSet_of_triangleFree ht u,rfl⟩
  have := codegree_bound ht hi v w pair
  have cv := cap v
  have cw := cap w
  omega

#print axioms four_forces_seven
#print axioms codegree_bound
#print axioms row_degree
#print axioms three_private
end TwoContacts.Kernel
