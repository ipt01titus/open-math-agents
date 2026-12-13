import Instantiate
import All2
import All3

/-! Two filters for the remaining Ramsey (3,8) cases.
The statements retain the full contact and pivot conditions of the parent.
The proof uses the complete degree-two theorem from the previous build. -/
namespace Sixteen
open Finset SimpleGraph RamseyNumbers RamseyCensus
open OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2

def Branch3 (p : Graph → Prop) : Prop :=
  ∀ (V I : Type) [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
    (D : SimpleGraph V) [DecidableRel D.Adj] (y : V) (M : I → Finset V),
    Fintype.card V = 20 → Fintype.card I = 7 →
    D.CliqueFree 3 → Dᶜ.CliqueFree 7 → 42 ≤ D.edgeFinset.card → D.edgeFinset.card ≤ 49 →
    D.degree y = 3 → (∀ u, D.degree y ≤ D.degree u) →
    (∀ u, D.degree u = D.degree y →
      (∑ z ∈ D.neighborFinset u, D.degree z) ≤ ∑ z ∈ D.neighborFinset y, D.degree z) →
    (let B := Dᶜ.neighborFinset y
     let K := D.induce (B : Set V)
     B.card = 16 ∧ K.CliqueFree 3 ∧ Kᶜ.CliqueFree 6 ∧ K.edgeFinset.card ≤ 37 ∧
       (D.edgeFinset.card = 49 → K.edgeFinset.card ≤ 36) ∧
       (K.edgeFinset.card = 37 → ∀ a, D.degree a = 3 → ∃ b, D.Adj a b ∧ D.degree b = 3) ∧
       ∃ f : Fin 16 ≃ ↥(B : Set V), p (K.comap f)) →
    (∀ i, Maximal (fun U : Finset V => Dᶜ.IsClique U) (M i)) →
    (D.edgeFinset.card = 49 → ∀ i, (M i).card = 6) →
    (∀ x, 1 ≤ (univ.filter fun i => x ∈ M i).card ∧
      (univ.filter fun i => x ∈ M i).card + D.degree x ≤ 7) →
    ∃ (J : Finset I) (S : Finset V), Dᶜ.IsClique S ∧
      (∀ a ∈ J, Disjoint (M a) S) ∧ 8 ≤ J.card + S.card

def SmallCase : Prop :=
  ∀ (V I : Type) [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
    (D : SimpleGraph V) [DecidableRel D.Adj] (y : V) (M : I → Finset V),
    Fintype.card V = 20 → Fintype.card I = 7 →
    D.CliqueFree 3 → Dᶜ.CliqueFree 7 → 42 ≤ D.edgeFinset.card → D.edgeFinset.card ≤ 49 →
    D.degree y = 4 → (∀ u, D.degree y ≤ D.degree u) →
    (∀ u, D.degree u = D.degree y →
      (∑ z ∈ D.neighborFinset u, D.degree z) ≤ ∑ z ∈ D.neighborFinset y, D.degree z) →
    (let B := Dᶜ.neighborFinset y
     let K := D.induce (B : Set V)
     B.card = 15 ∧ K.CliqueFree 3 ∧ Kᶜ.CliqueFree 6 ∧ K.edgeFinset.card ≤ 30) →
    (∀ i, Maximal (fun U : Finset V => Dᶜ.IsClique U) (M i)) →
    (D.edgeFinset.card = 49 → ∀ i, (M i).card = 6) →
    (∀ x, 1 ≤ (univ.filter fun i => x ∈ M i).card ∧
      (univ.filter fun i => x ∈ M i).card + D.degree x ≤ 7) →
    ∃ (J : Finset I) (S : Finset V), Dᶜ.IsClique S ∧
      (∀ a ∈ J, Disjoint (M a) S) ∧ 8 ≤ J.card + S.card


def CatalogueCase : Prop := Branch3 (fun G => Covered G low)
def DenseCase : Prop := Branch3 (fun G => ∃ d : DecidableRel G.Adj, let _ := d;
    (∀ v, 4 ≤ G.degree v) ∧ ∃ v, G.degree v = 4)

set_option maxRecDepth 20000 in
theorem dispatch (one : CatalogueCase) (two : DenseCase) : Middle := by
  intro W I fw dw fi di D dec y M n num tri free lb ub dy mn mx seed maximal sizes column
  classical
  let B := Dᶜ.neighborFinset y
  let K := D.induce (B : Set W)
  have card : Fintype.card ↥(B : Set W) = 16 := (Fintype.card_coe B).trans seed.1
  let f := (Fintype.equivFinOfCardEq card).symm
  let G := K.comap f
  let inc : G ↪g K := SimpleGraph.Embedding.comap f.toEmbedding K
  have gt := CliqueFree.comap inc.isContained seed.2.1
  have gf := CliqueFree.comap (SimpleGraph.Embedding.complEquiv inc).isContained seed.2.2.1
  have ec : K.edgeFinset.card ≤ 37 := seed.2.2.2.1
  have ec' : G.edgeFinset.card ≤ 37 := by
    have h := Fintype.card_le_of_embedding inc.toCopy.mapEdgeSet
    rw [G.card_edgeSet,K.card_edgeSet] at h
    exact h.trans ec
  have finish (h : Covered G low) :=
    one W I D y M n num tri free lb ub dy mn mx
      ⟨seed.1,seed.2.1,seed.2.2.1,ec,seed.2.2.2.2.1,seed.2.2.2.2.2,f,h⟩ maximal sizes column
  rcases Sixteen.split G gt gf ec' with a|b|c
  · exact finish (migrate (src:=rc3_2) (xs:=low) (targets:=tab2) ec' a all2)
  · exact finish (migrate (src:=rc4_3) (xs:=low) (targets:=tab3) ec' b all3)
  · apply two W I D y M n num tri free lb ub dy mn mx _ maximal sizes column
    refine ⟨seed.1,seed.2.1,seed.2.2.1,ec,seed.2.2.2.2.1,seed.2.2.2.2.2,f,?_⟩
    exact ⟨inferInstance,c⟩

theorem fourth (small : SmallCase)
    {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
    (D : SimpleGraph V) [DecidableRel D.Adj] (M : I → Finset V)
    (n : Fintype.card V = 20) (num : Fintype.card I = 7)
    (tri : D.CliqueFree 3) (free : Dᶜ.CliqueFree 7)
    (lb : 42 ≤ D.edgeFinset.card) (ub : D.edgeFinset.card ≤ 49)
    (maximal : ∀ i, Maximal (fun U : Finset V => Dᶜ.IsClique U) (M i))
    (sizes : D.edgeFinset.card = 49 → ∀ i, (M i).card = 6)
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

theorem upper_tight : Middle → SmallCase → IsGraphRamsey 28 3 8 := by
  classical
  intro three middle
  rintro G ⟨ht,hi⟩
  obtain ⟨v,dv,lb,ub,regular⟩ := select_core G ht hi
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
  obtain ⟨M,maximal,sizes,column,lim⟩ := maximal_contacts D A nN tri free rows cap
  have six (e : D.edgeFinset.card = 49) (i : N) : (M i).card = 6 := by
    have a : (A i).card + 1 = G.degree i.val := row_card G ht v i
    have b := regular e i.val
    have c := sizes i
    omega
  have low := at_least_four three D M nB nN tri free lb ub maximal six column lim
    (fun eq => regular_weight G ht hi (regular eq) v)
  apply fourth middle D M nB nN tri free lb ub maximal six column lim low
  intro eq
  exact no_regular three G ht hi (regular eq) v nB free eq low

theorem remaining_two (three : Middle) (a : SmallCase) :
    classicalRamsey 3 8 = 28 := by
  have result := upper_tight three a

  rw [classicalRamsey_eq_sInf]
  apply IsLeast.csInf_eq
  refine ⟨result, ?_⟩
  intro n hn
  by_contra! smaller
  have mono : Monotone (fun m => IsGraphRamsey m 3 8) :=
    monotone_nat_of_le_succ fun m => IsGraphRamsey.succ m 3 8
  exact OMA.R_RamseyNumbers_ramsey_number_three_eight_R3.twentyseven_fails
    (mono (show n ≤ 27 by omega) hn)


theorem remaining_three (one : CatalogueCase) (two : DenseCase) (a : SmallCase) :
    classicalRamsey 3 8 = 28 := remaining_two (dispatch one two) a

theorem from_parent (three : H2) (a : SmallCase) : classicalRamsey 3 8 = 28 := by
  apply remaining_two _ a
  intro W I fw dw fi di D dec y M n num tri free lb ub dy mn mx seed maximal sizes column
  exact three W I D y M n num tri free lb ub dy mn mx
    ⟨seed.1,seed.2.1,seed.2.2.1,seed.2.2.2.1⟩ maximal sizes column

#print axioms from_parent
#print axioms dispatch
#print axioms fourth
#print axioms upper_tight
#print axioms remaining_two
#print axioms remaining_three
end Sixteen
