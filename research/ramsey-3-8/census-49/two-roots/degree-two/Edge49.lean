import Parent
import Bound

/-!
The degree-two branch is impossible when the first graph has 49 edges.
Uses the Graver-Yackel density theorem formalized in the R(3,7) proof.
-/
open SimpleGraph Finset
namespace TwoContacts
open OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2

theorem forty_any {W : Type} [Fintype W] [DecidableEq W]
    (K : SimpleGraph W) [DecidableRel K.Adj] (n : Fintype.card W = 17)
    (kt : K.CliqueFree 3) (kf : Kᶜ.CliqueFree 6) : 40 ≤ K.edgeFinset.card := by
  let f := (Fintype.equivFinOfCardEq n).symm.toEmbedding
  let H := K.comap f
  let emb : H ↪g K := SimpleGraph.Embedding.comap f K
  have sm := Fintype.card_le_of_embedding emb.toCopy.mapEdgeSet
  rw [H.card_edgeSet,K.card_edgeSet] at sm
  apply le_trans _ sm
  exact Deldor14.RamseyDensity.forty H (kt.comap emb.isContained)
    (kf.comap (SimpleGraph.Embedding.complEquiv emb).isContained)

theorem no_two_at_49 {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
    (D : SimpleGraph V) [DecidableRel D.Adj] (y : V) (M : I → Finset V)
    (n : Fintype.card V = 20) (num : Fintype.card I = 7) (tri : D.CliqueFree 3)
    (dy : D.degree y = 2)
    (seed : let B := Dᶜ.neighborFinset y
            let K := D.induce (B : Set V)
            B.card = 17 ∧ K.CliqueFree 3 ∧ Kᶜ.CliqueFree 6)
    (ind : ∀ i, Dᶜ.IsClique (M i))
    (sizes : D.edgeFinset.card = 49 → ∀ i, (M i).card = 6)
    (cap : ∀ x, (univ.filter fun i => x ∈ M i).card + D.degree x ≤ 7) :
    D.edgeFinset.card ≠ 49 := by
  intro hi
  let B := Dᶜ.neighborFinset y
  let K := D.induce (B : Set V)
  have lower := forty_any K ((Fintype.card_coe B).trans seed.1) seed.2.1 seed.2.2
  have tight := tight_columns D M n num hi (sizes hi) ind cap
  have h (z : V) (hz : z ∈ D.neighborFinset y) : 5 ≤ D.degree z := by
    have := tight y z ((D.mem_neighborFinset ..).mp hz)
    omega
  have big := sum_le_sum h
  rw [sum_const,D.card_neighborFinset_eq_degree,dy] at big
  have cost : K.edgeFinset.card + ∑ z ∈ D.neighborFinset y, D.degree z = D.edgeFinset.card :=
    removed_eq D tri y
  norm_num at big
  omega

#print axioms no_two_at_49
end TwoContacts
