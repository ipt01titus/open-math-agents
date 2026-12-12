import RCMin
import RCSevenData
import RCRD4

namespace RamseyCensus
open Finset SimpleGraph
open scoped Classical

theorem collapseTable : ∀ i : Fin rc4_4.size,
    let target := (collapse[i.val]?.getD (0,0)).1
    let p := readOrder 16 (collapse[i.val]?.getD (0,0)).2
    target < seven.size ∧ (∀ x y, p x = p y → x = y) ∧
      ∀ x y : Fin 17, edge rc4_4[i] x y = edge (seven[target]?.getD #[]) (p x) (p y) := by
  decide +kernel

theorem seedsDegree4 : ∀ j : Fin c5_12.size, ∃ k : Fin rc4_0.size, IsSeed 12 c5_12[j] rc4_0[k] := by
  unfold IsSeed
  decide +kernel

theorem complete6_17_of_steps
    (roots4_0 : Window (fun j => RootStep 6 13 (rc4_0[j]?.getD #[]) rc4_1) 0 rc4_0.size)
    (roots4_1 : Window (fun j => RootStep 6 14 (rc4_1[j]?.getD #[]) rc4_2) 0 rc4_1.size)
    (roots4_2 : Window (fun j => RootStep 6 15 (rc4_2[j]?.getD #[]) rc4_3) 0 rc4_2.size)
    (roots4_3 : Window (fun j => RootStep 6 16 (rc4_3[j]?.getD #[]) rc4_4) 0 rc4_3.size) : Complete 6 17 seven := by
  classical
  intro G tri free
  let : DecidableRel G.Adj := Classical.decRel _
  obtain ⟨v,deg⟩ := exists_degree_four G tri free
  have cb : Fintype.card (Gᶜ.neighborSet v) = 12 := by
    rw [SimpleGraph.card_neighborSet_eq_degree, SimpleGraph.degree_compl, Fintype.card_fin, deg]
  have ca : Fintype.card (G.neighborSet v) = 4 := by rw [G.card_neighborSet_eq_degree,deg]
  let ae := (Fintype.equivFinOfCardEq ca).symm
  let be := (Fintype.equivFinOfCardEq cb).symm
  let a : Fin 4 ↪ Fin 17 := ae.toEmbedding.trans (.subtype _)
  let b : Fin 12 ↪ Fin 17 := be.toEmbedding.trans (.subtype _)
  have adj (i : Fin 4) : G.Adj v (a i) := (ae i).property
  have anti (i : Fin 12) : Gᶜ.Adj v (b i) := (be i).property
  obtain ⟨j,h⟩ := seedFits b anti tri free complete5_12 seedsDegree4
  obtain ⟨k,hk⟩ := extendFits tri free h (w := a 0) (by exact fun no => no (adj 0)) (adj 0).symm (stepAtIndex roots4_0 j)
  obtain ⟨l,hl⟩ := extendFits tri free hk (w := a 1) (by
    simp only [Set.mem_insert_iff,Set.mem_ofPred_eq,not_or,not_not]
    exact ⟨a.injective.ne (by decide),adj 1⟩) (adj 1).symm (stepAtIndex roots4_1 k)
  obtain ⟨m,hm⟩ := extendFits tri free hl (w := a 2) (by
    simp only [Set.mem_insert_iff,Set.mem_ofPred_eq,not_or,not_not]
    exact ⟨a.injective.ne (by decide),a.injective.ne (by decide),adj 2⟩) (adj 2).symm (stepAtIndex roots4_2 l)
  obtain ⟨endIdx,ft,_,_,_,graph⟩ := extendFits tri free hm (w := a 3) (by
    simp only [Set.mem_insert_iff,Set.mem_ofPred_eq,not_or,not_not]
    exact ⟨a.injective.ne (by decide),a.injective.ne (by decide),a.injective.ne (by decide),adj 3⟩) (adj 3).symm (stepAtIndex roots4_3 m)
  obtain ⟨bound,inj,eq⟩ := collapseTable endIdx
  let key := (collapse[endIdx.val]?.getD (0,0)).1
  let perm := Equiv.ofBijective _ ⟨inj,Finite.injective_iff_surjective.mp inj⟩
  let fe := Equiv.ofBijective ft ⟨ft.injective,Finite.injective_iff_surjective.mp ft.injective⟩
  refine ⟨⟨key,bound⟩,perm.symm.trans fe,?_⟩
  intro i j
  have h := (graph (perm.symm i) (perm.symm j)).trans (iff_of_eq (congrArg (fun x => x = true) (eq (perm.symm i) (perm.symm j))))
  change _ ↔ edge (seven[key]?.getD #[]) (perm (perm.symm i)) (perm (perm.symm j)) = true at h
  change G.Adj (ft (perm.symm i)) (ft (perm.symm j)) ↔ edge seven[key] i j = true
  have keyBound : key < seven.size := bound
  simpa [keyBound] using h
#print axioms complete6_17_of_steps
end RamseyCensus
