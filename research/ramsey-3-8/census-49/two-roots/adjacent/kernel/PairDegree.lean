import Avoid

/-! Two independent vertices of degree at most three in a 16-vertex
seed without triangles or independent sixes both have degree three. -/
namespace LastPair
open Finset SimpleGraph RamseyCensus Sixteen NextRoot
open OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2

lemma pairDegree {U : Type} [Fintype U] [DecidableEq U]
    (K : SimpleGraph U) [DecidableRel K.Adj]
    (n : Fintype.card U = 16) (tri : K.CliqueFree 3) (free : Kᶜ.CliqueFree 6)
    (X : Finset U) (sx : X.card = 2) (ix : Kᶜ.IsClique X)
    (cap : ∀ a ∈ X, K.degree a ≤ 3) (a : U) (ha : a ∈ X) : K.degree a = 3 := by
  by_contra bad
  let F (u : U) := K.neighborFinset u
  let A := X.biUnion F
  let B := univ \ (X ∪ A)
  have few : A.card < 6 := calc
    _ ≤ ∑ i ∈ X, (F i).card := card_biUnion_le
    _ < ∑ _i ∈ X, 3 := sum_lt_sum (fun i h => cap i h)
      ⟨a,ha,lt_of_le_of_ne (cap a ha) bad⟩
    _ = 6 := by simp [sx]
  have size : 9 ≤ B.card := by
    unfold B
    rw [card_sdiff_of_subset (subset_univ _),card_univ,n]
    have := card_union_le X A
    omega
  obtain ⟨f,hf⟩ := Function.Embedding.exists_of_card_le_finset
    (α:=Fin 9) (s:=B) (by simpa using size)
  let inc : K.comap f ↪g K := SimpleGraph.Embedding.comap f K
  apply nine_works (K.comap f)
  refine ⟨tri.comap inc.isContained,?_⟩
  intro S h
  have out (u : U) (hu : u ∈ S.map f) : u ∉ X ∪ A := by
    obtain ⟨i,_,rfl⟩ := mem_map.mp hu
    exact (mem_sdiff.mp (hf ⟨i,rfl⟩)).2
  have dis : Disjoint X (S.map f) :=
    Finset.disjoint_left.mpr fun u hx hu => out u hu (mem_union_left _ hx)
  apply free (X ∪ S.map f)
  refine ⟨?_,by rw [card_union_of_disjoint dis,card_map,sx,h.2]⟩
  apply NextRoot.combine ix
  · intro u hu v hv ne
    obtain ⟨i,hi,rfl⟩ := mem_map.mp hu
    obtain ⟨j,hj,rfl⟩ := mem_map.mp hv
    exact ⟨ne,(h.1 hi hj (fun e => ne (congrArg f e))).2⟩
  intro x hx u hu e
  exact out u hu (mem_union_right _ (mem_biUnion.mpr ⟨x,hx,(K.mem_neighborFinset ..).mpr e⟩))

#print axioms pairDegree
end LastPair
