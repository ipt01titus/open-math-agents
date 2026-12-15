import Private28

/-! Sixteen.fourth with the stronger row hypothesis of RootCount.Four. -/
namespace Sixteen
open Finset SimpleGraph RamseyNumbers RamseyCensus
open OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2

theorem four_clean (small : RootCount.Four)
    {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
    (D : SimpleGraph V) [DecidableRel D.Adj] (M : I → Finset V)
    (n : Fintype.card V = 20) (num : Fintype.card I = 7)
    (tri : D.CliqueFree 3) (free : Dᶜ.CliqueFree 7)
    (lb : 42 ≤ D.edgeFinset.card) (ub : D.edgeFinset.card ≤ 49)
    (maximal : ∀ i, Maximal (fun U : Finset V => Dᶜ.IsClique U) (M i))
    (sizes : 48 ≤ D.edgeFinset.card → ∀ i, (M i).card = 6)
    (column : ∀ x, 1 ≤ (univ.filter fun i => x ∈ M i).card ∧
      (univ.filter fun i => x ∈ M i).card + D.degree x ≤ 7)
    (lim : TwoContacts.Limit D M)
    (lower : ∀ x, 4 ≤ D.degree x)
    (regular : D.edgeFinset.card = 49 → (Low D).Nonempty →
       (∀ a ∈ Low D, (∑ z ∈ D.neighborFinset a, D.degree z) ≤ 18) → False) :
    False := by
  classical
  have pos : (univ : Finset V).Nonempty := card_pos.mp (by rw [card_univ,n]; decide)
  obtain ⟨x,_,least⟩ := Finset.exists_min_image univ (fun v => D.degree v) pos
  let L := univ.filter (fun v => D.degree v = D.degree x)
  let weight (v : V) := ∑ z ∈ D.neighborFinset v, D.degree z
  have hx : x ∈ L := mem_filter.mpr ⟨mem_univ _,rfl⟩
  obtain ⟨y,hy,best⟩ := Finset.exists_max_image L weight ⟨x,hx⟩
  have equal := (mem_filter.mp hy).2
  have low (v : V) : D.degree y ≤ D.degree v := equal.le.trans (least v (mem_univ _))
  have top (v : V) (hv : D.degree v = D.degree y) : weight v ≤ weight y :=
    best v (mem_filter.mpr ⟨mem_univ _,hv.trans equal⟩)
  have upper : D.degree y ≤ 4 := by
    by_contra! h
    have total := sum_le_sum (s := univ) (fun v _ => (show 5 ≤ D.degree v from Nat.le_trans h (low v)))
    rw [sum_const,card_univ,n,D.sum_degrees_eq_twice_card_edges] at total
    norm_num at total
    omega
  let B := Dᶜ.neighborFinset y
  let K := D.induce (B : Set V)
  have card : B.card = 20 - 1 - D.degree y := by
    change Dᶜ.degree y = _
    rw [degree_compl,n]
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
  have cost : K.edgeFinset.card + weight y = D.edgeFinset.card := removed_eq D tri y

  have dy : D.degree y = 4 := le_antisymm upper (lower y)
  have sz : B.card = 15 := by omega
  by_cases le : K.edgeFinset.card ≤ 30
  · obtain ⟨J,S,h,miss,big⟩ := small V I D y M n num tri free lb ub dy low top
      ⟨sz,kt,kf,le⟩ maximal sizes column
    have := lim J S h miss
    omega
  have full : D.edgeFinset.card = 49 := by
    by_contra bad
    obtain ⟨a,da,r⟩ := pivot_below_49 D n tri free (by omega) lower ⟨y,dy⟩
    have best := top a (da.trans dy.symm)
    change D.edgeFinset.card ≤ 30 + weight a at r
    omega
  apply regular full ⟨y,mem_filter.mpr ⟨mem_univ _,dy⟩⟩
  intro a ha
  have da : D.degree a = 4 := (mem_filter.mp ha).2
  have ta : (∑ z ∈ D.neighborFinset a, D.degree z) ≤ weight y := top a (da.trans dy.symm)
  omega

#print axioms four_clean
end Sixteen
