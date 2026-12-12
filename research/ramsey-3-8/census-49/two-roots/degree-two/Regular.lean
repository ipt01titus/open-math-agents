import Edge49

/-!
A seven-regular triangle-free graph on 28 vertices with no independent
eight has at most four common neighbours at each pair of distinct vertices.
The proof is independent of the finite contact search.
-/
namespace TwoContacts
open SimpleGraph Finset
open OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2

lemma degree_at_least_three {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
    (D : SimpleGraph V) [DecidableRel D.Adj] (y : V) (M : I → Finset V)
    (n : Fintype.card V = 20) (num : Fintype.card I = 7) (tri : D.CliqueFree 3)
    (free : Dᶜ.CliqueFree 7) (edges : D.edgeFinset.card = 49)
    (ind : ∀ i, Dᶜ.IsClique (M i)) (sizes : ∀ i, (M i).card = 6)
    (cap : ∀ x, (univ.filter fun i => x ∈ M i).card + D.degree x ≤ 7) :
    3 ≤ D.degree y := by
  by_contra! h
  have sm := nonneighbors_lt eighteen_works D tri free y
  rw [degree_compl,n] at sm
  have dy : D.degree y = 2 := by omega
  let B := Dᶜ.neighborFinset y
  let K := D.induce (B : Set V)
  have card : B.card = 17 := by
    change Dᶜ.degree y = _
    rw [degree_compl,n,dy]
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
  exact no_two_at_49 D y M n num tri dy ⟨card,kt,kf⟩ ind (fun _ => sizes) cap edges

theorem common_at_most_four (G : SimpleGraph (Fin 28)) [DecidableRel G.Adj]
    (ht : G.CliqueFree 3) (hi : Gᶜ.CliqueFree 8) (reg : ∀ z, G.degree z = 7)
    (v w : Fin 28) (different : v ≠ w) :
    (G.neighborFinset v ∩ G.neighborFinset w).card ≤ 4 := by
  by_cases adj : G.Adj v w
  · have dis : Disjoint (G.neighborFinset v) (G.neighborFinset w) := by
      apply Finset.disjoint_left.mpr
      intro x hx hx'
      have h := (G.mem_neighborFinset ..).mp hx'
      exact G.isIndepSet_neighborSet_of_triangleFree ht v adj
        ((G.mem_neighborFinset ..).mp hx) h.ne h
    rw [Finset.disjoint_iff_inter_eq_empty.mp dis,card_empty]
    decide
  let N := G.neighborFinset v
  let B := Gᶜ.neighborFinset v
  let D := G.induce (B : Set (Fin 28))
  let A (i : N) := (univ : Finset B).filter fun x => G.Adj i.val x.val
  let y : B := ⟨w,(Gᶜ.mem_neighborFinset ..).mpr ⟨different,adj⟩⟩
  have nN : Fintype.card N = 7 := (Fintype.card_coe N).trans (reg v)
  have nB : Fintype.card B = 20 := by
    rw [Fintype.card_coe]
    change Gᶜ.degree v = 20
    rw [G.degree_compl, Fintype.card_fin,reg]
  have edges : D.edgeFinset.card = 49 := by
    have total := G.sum_degrees_eq_twice_card_edges
    have bal : D.edgeFinset.card + ∑ x ∈ G.neighborFinset v, G.degree x =
        G.edgeFinset.card := removed_eq G ht v
    simp [reg] at total bal
    omega
  obtain ⟨tri,free,rows,lim⟩ := neighborhood_data G v ht hi
  have column (x : B) : (univ.filter fun i => x ∈ A i).card + D.degree x ≤ 7 := by
    let J := (univ : Finset N).filter fun i => x ∈ A i
    have nc : Dᶜ.IsClique (D.neighborFinset x) := by
      intro a ha b hb ne
      exact ⟨ne,D.isIndepSet_neighborSet_of_triangleFree tri x
        ((D.mem_neighborFinset ..).mp ha) ((D.mem_neighborFinset ..).mp hb) ne⟩
    have h := lim J (D.neighborFinset x) nc (by
      intro i h
      apply Finset.disjoint_left.mpr
      intro z hz hz'
      have b := (D.mem_neighborFinset ..).mp hz'
      exact (rows i (mem_filter.mp h).2 hz b.ne).2 b)
    exact h
  have sixA (i : N) : (A i).card = 6 := by
    have t : (A i).card + 1 = G.degree i.val := row_card G ht v i
    rw [reg] at t
    omega
  have low := degree_at_least_three D y A nB nN tri free edges rows sixA column
  let inc : N ↪ Fin 28 := Function.Embedding.subtype _
  let C := (univ : Finset N).filter fun i => y ∈ A i
  have sub : G.neighborFinset v ∩ G.neighborFinset w ⊆ C.map inc := by
    intro x hx
    obtain ⟨a,b⟩ := mem_inter.mp hx
    refine mem_map.mpr ⟨⟨x,a⟩,mem_filter.mpr ⟨mem_univ _,?_⟩,rfl⟩
    exact mem_filter.mpr ⟨mem_univ _,((G.mem_neighborFinset ..).mp b).symm⟩
  have bound := card_le_card sub
  rw [card_map] at bound
  have cap : C.card + D.degree y ≤ 7 := column y
  omega

#print axioms common_at_most_four
end TwoContacts
