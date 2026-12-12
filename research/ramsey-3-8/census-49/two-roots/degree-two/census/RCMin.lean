import RCThree
namespace RamseyCensus
open Finset SimpleGraph
open scoped Classical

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
#print axioms exists_degree_four
end RamseyCensus
