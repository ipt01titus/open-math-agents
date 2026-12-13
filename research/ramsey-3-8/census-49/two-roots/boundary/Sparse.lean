import RCSeven
import Codegree

/-! Reuse the partial rooted enumerations at size 16. -/
namespace Sixteen
open Finset SimpleGraph RamseyCensus
open OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2

abbrev V := Fin 16
abbrev Graph := SimpleGraph V

def Covered (G : Graph) (xs : Array Code) :=
  ∃ j : Fin xs.size, Represents G xs[j]

theorem close {G : Graph} {z : V} {S : Set V} {g : Code} (h : Fits G z S 16 g) :
    Represents G g := by
  obtain ⟨f,_,_,_,eq⟩ := h
  exact ⟨Equiv.ofBijective f ⟨f.injective,Finite.injective_iff_surjective.mp f.injective⟩,eq⟩

theorem sparse2 (G : Graph) [DecidableRel G.Adj]
    (tri : G.CliqueFree 3) (free : Gᶜ.CliqueFree 6) (v : V) (deg : G.degree v = 2) :
    Covered G rc3_2 := by
  classical
  have cb : Fintype.card (Gᶜ.neighborSet v) = 13 := by
    rw [SimpleGraph.card_neighborSet_eq_degree, SimpleGraph.degree_compl, Fintype.card_fin, deg]
  have ca : Fintype.card (G.neighborSet v) = 2 := by rw [G.card_neighborSet_eq_degree,deg]
  let ae := (Fintype.equivFinOfCardEq ca).symm
  let be := (Fintype.equivFinOfCardEq cb).symm
  let a : Fin 2 ↪ Fin 16 := ae.toEmbedding.trans (.subtype _)
  let b : Fin 13 ↪ Fin 16 := be.toEmbedding.trans (.subtype _)
  have adj (i : Fin 2) : G.Adj v (a i) := (ae i).property
  have anti (i : Fin 13) : Gᶜ.Adj v (b i) := (be i).property
  obtain ⟨j,h⟩ := seedFits b anti tri free complete5_13 seedsDegree3
  obtain ⟨k,hk⟩ := extendFits tri free h (w := a 0) (by exact fun no => no (adj 0)) (adj 0).symm (stepAtIndex roots3_0 j)
  obtain ⟨l,hl⟩ := extendFits tri free hk (w := a 1) (by
    simp only [Set.mem_insert_iff,Set.mem_ofPred_eq,not_or,not_not]
    exact ⟨a.injective.ne (by decide),adj 1⟩) (adj 1).symm (stepAtIndex roots3_1 k)
  exact ⟨l,close hl⟩

theorem sparse3 (G : Graph) [DecidableRel G.Adj]
    (tri : G.CliqueFree 3) (free : Gᶜ.CliqueFree 6) (v : V) (deg : G.degree v = 3) :
    Covered G rc4_3 := by
  classical
  have cb : Fintype.card (Gᶜ.neighborSet v) = 12 := by
    rw [SimpleGraph.card_neighborSet_eq_degree, SimpleGraph.degree_compl, Fintype.card_fin, deg]
  have ca : Fintype.card (G.neighborSet v) = 3 := by rw [G.card_neighborSet_eq_degree,deg]
  let ae := (Fintype.equivFinOfCardEq ca).symm
  let be := (Fintype.equivFinOfCardEq cb).symm
  let a : Fin 3 ↪ Fin 16 := ae.toEmbedding.trans (.subtype _)
  let b : Fin 12 ↪ Fin 16 := be.toEmbedding.trans (.subtype _)
  have adj (i : Fin 3) : G.Adj v (a i) := (ae i).property
  have anti (i : Fin 12) : Gᶜ.Adj v (b i) := (be i).property
  obtain ⟨j,h⟩ := seedFits b anti tri free complete5_12 seedsDegree4
  obtain ⟨k,hk⟩ := extendFits tri free h (w := a 0) (by exact fun no => no (adj 0)) (adj 0).symm (stepAtIndex roots4_0 j)
  obtain ⟨l,hl⟩ := extendFits tri free hk (w := a 1) (by
    simp only [Set.mem_insert_iff,Set.mem_ofPred_eq,not_or,not_not]
    exact ⟨a.injective.ne (by decide),adj 1⟩) (adj 1).symm (stepAtIndex roots4_1 k)
  obtain ⟨m,hm⟩ := extendFits tri free hl (w := a 2) (by
    simp only [Set.mem_insert_iff,Set.mem_ofPred_eq,not_or,not_not]
    exact ⟨a.injective.ne (by decide),a.injective.ne (by decide),adj 2⟩) (adj 2).symm (stepAtIndex roots4_2 l)
  exact ⟨m,close hm⟩


theorem split (G : Graph) [DecidableRel G.Adj] (tri : G.CliqueFree 3) (free : Gᶜ.CliqueFree 6)
    (cap : G.edgeFinset.card ≤ 37) :
    Covered G rc3_2 ∨ Covered G rc4_3 ∨
      ((∀ v, 4 ≤ G.degree v) ∧ ∃ v, G.degree v = 4) := by
  have small (v : V) : 2 ≤ G.degree v := by
    have h := nonneighbors_lt fourteen_works G tri free v
    rw [degree_compl,Fintype.card_fin] at h
    omega
  by_cases two : ∃ v, G.degree v = 2
  · exact .inl (sparse2 G tri free two.choose two.choose_spec)
  by_cases three : ∃ v, G.degree v = 3
  · exact .inr (.inl (sparse3 G tri free three.choose three.choose_spec))
  right
  right
  push Not at two three
  have ge (v : V) : 4 ≤ G.degree v := by
    have := small v
    have := two v
    have := three v
    omega
  refine ⟨ge,?_⟩
  by_contra! no
  have lower := sum_le_sum (s := univ) (fun v _ => (show 5 ≤ G.degree v from
    Nat.lt_of_le_of_ne (ge v) (Ne.symm (no v))))
  rw [sum_const,card_univ,Fintype.card_fin,G.sum_degrees_eq_twice_card_edges] at lower
  norm_num at lower
  omega

#print axioms split
end Sixteen
