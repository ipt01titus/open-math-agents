import SparseRoot
import TotalRoot

/-! Reassembling any failed extension transfers the global lower bound of 97 edges
back to a size-six condition on every row at m = 48. -/
open Finset SimpleGraph RamseyNumbers Sixteen NextRoot
open OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2
namespace RootCount

theorem lower97 (three : Three) (four : Four) (G : SimpleGraph (Fin 28)) [DecidableRel G.Adj]
    (ht : G.CliqueFree 3) (hi : Gᶜ.CliqueFree 8) : 97 ≤ G.edgeFinset.card := by
  classical
  apply (dense G ht hi ?_).1
  intro v dv
  by_contra! small
  have lb : 42 ≤ rest G v := by
    obtain ⟨K,dec,tri,free,sub⟩ := extract_anti (m:=20) G ht hi v
      (by rw [G.degree_compl,Fintype.card_fin]; omega)
    exact (@density 20 (Or.inl rfl) K dec tri free).trans sub
  let N := G.neighborFinset v
  let B := Gᶜ.neighborFinset v
  let D := G.induce (B : Set (Fin 28))
  let A (i : N) := (univ : Finset B).filter fun x => G.Adj i.val x.val
  have nN : Fintype.card N = 7 := (Fintype.card_coe N).trans dv
  have nB : Fintype.card B = 20 := by
    rw [Fintype.card_coe]
    change Gᶜ.degree v = 20
    rw [G.degree_compl, Fintype.card_fin,dv]
  obtain ⟨tri,free,rows,cap⟩ := neighborhood_data G v ht hi
  obtain ⟨M,maximal,_,column,lim⟩ := maximal_contacts D A nN tri free rows cap
  exact sparse_stop three four D M nB nN tri free lb (show rest G v ≤ 47 by omega)
    maximal column lim

theorem full_rows (three : Three) (four : Four)
    {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
    (D : SimpleGraph V) [DecidableRel D.Adj] (M : I → Finset V)
    (n : Fintype.card V = 20) (num : Fintype.card I = 7)
    (tri : D.CliqueFree 3) (free : Dᶜ.CliqueFree 7)
    (stable : ∀ i, Dᶜ.IsClique (M i))
    (limit : ∀ (J : Finset I) (S : Finset V), Dᶜ.IsClique S →
      (∀ a ∈ J, Disjoint (M a) S) → J.card + S.card ≤ 7)
    (m : D.edgeFinset.card = 48) (i : I) : (M i).card = 6 := by
  obtain ⟨G,dec,ht,hi,eq⟩ := assemble D M n num tri free stable limit
  have lb := lower97 three four G ht hi
  have cap (j : I) : (M j).card ≤ 6 := by
    by_contra! h
    exact free.mono h _ ⟨stable j,rfl⟩
  by_contra ne
  have less := sum_lt_sum (s:=univ) (fun j _ => cap j)
    ⟨i,mem_univ _,lt_of_le_of_ne (cap i) ne⟩
  rw [sum_const,card_univ,num] at less
  norm_num at less
  omega

theorem lift_three (three : Three) (four : Four) : Frontier := by
  intro V I fv dv fi di D dec y M n num tri free lb ub dy mn mx seed maximal sizes column
  by_contra no
  apply no
  apply three V I D y M n num tri free lb ub dy mn mx seed maximal _ column
  intro big i
  by_cases m : D.edgeFinset.card = 49
  · exact sizes m i
  apply full_rows three four D M n num tri free (fun j => (maximal j).1) _ (by omega) i
  intro J S st miss
  by_contra! h
  exact no ⟨J,S,st,miss,h⟩

theorem lift_four (three : Three) (four : Four) : SmallCase := by
  intro V I fv dv fi di D dec y M n num tri free lb ub dy mn mx seed maximal sizes column
  by_contra no
  apply no
  apply four V I D y M n num tri free lb ub dy mn mx seed maximal _ column
  intro big i
  by_cases m : D.edgeFinset.card = 49
  · exact sizes m i
  apply full_rows three four D M n num tri free (fun j => (maximal j).1) _ (by omega) i
  intro J S st miss
  by_contra! h
  exact no ⟨J,S,st,miss,h⟩

theorem remaining (three : Three) (four : Four) : classicalRamsey 3 8 = 28 :=
  remaining_frontier (lift_three three four) (lift_four three four)

theorem step (three : Three) (four : Four) :
    OMA.R_RamseyNumbers_ramsey_number_three_eight_R3.H1 := by
  intro F A B D _ tri ind apart avoid _ _
  have middle := drop37 (lower_regular (frontier_split (lift_three three four)))
  exact obtain_violation (upper_tight middle (lift_four three four)) F A B D tri ind apart avoid

#print axioms lower97
#print axioms full_rows
#print axioms lift_three
#print axioms lift_four
#print axioms remaining
#print axioms step
end RootCount
