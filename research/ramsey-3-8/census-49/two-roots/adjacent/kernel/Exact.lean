import Direct

/-! Recover the 17-vertex lower bound by a degree-sum check on the seven
representatives in the earlier kernel classification. -/
namespace NextRoot
open Finset SimpleGraph RamseyCensus
open OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2

def volume (g : Code) : Nat :=
  ∑ i : Fin 17, ∑ j : Fin 17, if edge g i j = true then 1 else 0

theorem volume_eq {G : SimpleGraph (Fin 17)} [DecidableRel G.Adj] {g : Code}
    (h : Represents G g) : volume g = 2 * G.edgeFinset.card := by
  obtain ⟨e,eq⟩ := h
  rw [← G.sum_degrees_eq_twice_card_edges, ← Equiv.sum_comp e (fun i => G.degree i)]
  apply sum_congr rfl
  intro i _
  rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter]
  have ct := Finset.sum_boole (R:=Nat) (G.Adj (e i)) (univ : Finset (Fin 17))
  rw [Nat.cast_id] at ct
  rw [← ct, ← Equiv.sum_comp e (fun w => if G.Adj (e i) w then (1 : Nat) else 0)]
  simp only [eq]


set_option maxHeartbeats 0 in
theorem sums : ∀ j : Fin seven.size, 80 ≤ volume seven[j] := by
  unfold volume
  decide +kernel

theorem density17 : Forty := by
  intro W fw dw K dec n tri free
  let f := (Fintype.equivFinOfCardEq n).symm.toEmbedding
  let H := K.comap f
  let emb : H ↪g K := SimpleGraph.Embedding.comap f K
  have le := Fintype.card_le_of_embedding emb.toCopy.mapEdgeSet
  rw [H.card_edgeSet,K.card_edgeSet] at le
  obtain ⟨j,hj⟩ := complete6_17 H (tri.comap emb.isContained)
    (free.comap (SimpleGraph.Embedding.complEquiv emb).isContained)
  have eq := volume_eq hj
  have bound := sums j
  omega

theorem exact_extension : TightThree ↔ H2 := by
  refine ⟨fun a => tighten a density17,?_⟩
  intro h V I fv dv fi di D dec y M order num tri free lb ub dy mn mx seed maximal sizes column
  exact h V I D y M order num tri free lb ub dy mn mx
    ⟨seed.1,seed.2.1,seed.2.2.1,le_trans seed.2.2.2 (by decide)⟩ maximal sizes column

#print axioms density17
#print axioms exact_extension
end NextRoot
