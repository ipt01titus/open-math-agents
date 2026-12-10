import RCSeed
import RCL5_14
import RCRL3_0
import RCRL3_1
import RCRL3_2
namespace RamseyCensus
open Finset SimpleGraph
open scoped Classical
theorem seedsDegree3 : ∀ j : Fin c5_13.size, ∃ k : Fin rc3_0.size, IsSeed 13 c5_13[j] rc3_0[k] := by
  unfold IsSeed
  decide +kernel

theorem degree_three_impossible (G : SimpleGraph (Fin 17)) [DecidableRel G.Adj]
    (tri : G.CliqueFree 3) (free : Gᶜ.CliqueFree 6) (v : Fin 17) (deg : G.degree v = 3) : False := by
  classical
  have cb : Fintype.card (Gᶜ.neighborSet v) = 13 := by
    rw [SimpleGraph.card_neighborSet_eq_degree, SimpleGraph.degree_compl, Fintype.card_fin, deg]
  have ca : Fintype.card (G.neighborSet v) = 3 := by rw [G.card_neighborSet_eq_degree,deg]
  let ae := (Fintype.equivFinOfCardEq ca).symm
  let be := (Fintype.equivFinOfCardEq cb).symm
  let a : Fin 3 ↪ Fin 17 := ae.toEmbedding.trans (.subtype _)
  let b : Fin 13 ↪ Fin 17 := be.toEmbedding.trans (.subtype _)
  have adj (i : Fin 3) : G.Adj v (a i) := (ae i).property
  have anti (i : Fin 13) : Gᶜ.Adj v (b i) := (be i).property
  obtain ⟨j,h⟩ := seedFits b anti tri free complete5_13 seedsDegree3
  obtain ⟨k,hk⟩ := extendFits tri free h (w := a 0) (by exact fun no => no (adj 0)) (adj 0).symm (stepAtIndex roots3_0 j)
  obtain ⟨l,hl⟩ := extendFits tri free hk (w := a 1) (by
    simp only [Set.mem_insert_iff,Set.mem_ofPred_eq,not_or,not_not]
    exact ⟨a.injective.ne (by decide),adj 1⟩) (adj 1).symm (stepAtIndex roots3_1 k)
  obtain ⟨empty,_⟩ := extendFits tri free hl (w := a 2) (by
    simp only [Set.mem_insert_iff,Set.mem_ofPred_eq,not_or,not_not]
    exact ⟨a.injective.ne (by decide),a.injective.ne (by decide),adj 2⟩) (adj 2).symm (stepAtIndex roots3_2 l)
  exact Fin.elim0 empty

theorem degree_ge_four (G : SimpleGraph (Fin 17)) [DecidableRel G.Adj]
    (tri : G.CliqueFree 3) (free : Gᶜ.CliqueFree 6) (v : Fin 17) : 4 ≤ G.degree v := by
  classical
  by_contra! less
  by_cases three : G.degree v = 3
  · exact degree_three_impossible G tri free v three
  have cb : 14 ≤ Fintype.card (Gᶜ.neighborSet v) := by
    rw [SimpleGraph.card_neighborSet_eq_degree, SimpleGraph.degree_compl, Fintype.card_fin]
    omega
  let eqv := (Fintype.equivFin (Gᶜ.neighborSet v)).symm
  let b : Fin 14 ↪ Fin 17 := ((Fin.castLEEmb cb).trans eqv.toEmbedding).trans (.subtype _)
  have anti (i : Fin 14) : Gᶜ.Adj v (b i) := (eqv ((Fin.castLEEmb cb) i)).property
  let inc := SimpleGraph.Embedding.comap b G
  obtain ⟨empty,_⟩ := complete5_14 _ (tri.comap inc.isContained) (nonneighbors b anti free)
  exact Fin.elim0 empty

theorem degree_le_five (G : SimpleGraph (Fin 17)) [DecidableRel G.Adj]
    (tri : G.CliqueFree 3) (free : Gᶜ.CliqueFree 6) (v : Fin 17) : G.degree v ≤ 5 := by
  classical
  by_contra! h
  have b : 6 ≤ (G.neighborFinset v).card := by rw [G.card_neighborFinset_eq_degree]; omega
  obtain ⟨s,sub,card⟩ := Finset.exists_subset_card_eq b
  apply free s
  refine ⟨?_, card⟩
  intro x hx y hy nxy
  exact ⟨nxy,G.isIndepSet_neighborSet_of_triangleFree tri v
    ((G.mem_neighborFinset v x).mp (sub hx)) ((G.mem_neighborFinset v y).mp (sub hy)) nxy⟩

theorem exists_degree_four (G : SimpleGraph (Fin 17)) [DecidableRel G.Adj]
    (tri : G.CliqueFree 3) (free : Gᶜ.CliqueFree 6) : ∃ v, G.degree v = 4 := by
  classical
  by_contra! none
  have five (v : Fin 17) : G.degree v = 5 := by
    have := degree_ge_four G tri free v
    have := degree_le_five G tri free v
    have := none v
    omega
  have h := G.sum_degrees_eq_twice_card_edges
  simp [five] at h
  omega
#print axioms degree_ge_four
#print axioms exists_degree_four
end RamseyCensus
