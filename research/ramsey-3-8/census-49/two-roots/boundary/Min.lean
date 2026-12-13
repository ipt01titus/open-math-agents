import ThirtySix

/-! Reroot the graph when four common neighbours occur.
The regular graph argument adapts TwoContacts.common_at_most_four. -/
namespace Sixteen
open SimpleGraph Finset RamseyNumbers
open OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2

/-- Only nonregular cores with adjacent degree-three vertices can require 37 edges. -/
def Middle : Prop :=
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
       (K.edgeFinset.card = 37 → ∀ a, D.degree a = 3 → ∃ b, D.Adj a b ∧ D.degree b = 3)) →
    (∀ i, Maximal (fun U : Finset V => Dᶜ.IsClique U) (M i)) →
    (D.edgeFinset.card = 49 → ∀ i, (M i).card = 6) →
    (∀ x, 1 ≤ (univ.filter fun i => x ∈ M i).card ∧
      (univ.filter fun i => x ∈ M i).card + D.degree x ≤ 7) →
    ∃ (J : Finset I) (S : Finset V), Dᶜ.IsClique S ∧
      (∀ a ∈ J, Disjoint (M a) S) ∧ 8 ≤ J.card + S.card

theorem at_least_four (three : Middle)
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
    (strong : D.edgeFinset.card = 49 → ∀ a, D.degree a = 3 →
      13 ≤ ∑ z ∈ D.neighborFinset a, D.degree z) : ∀ w, 4 ≤ D.degree w := by
  intro w
  by_contra! fail
  have small := eighteen_works
  have two := TwoContacts.Kernel.degree_two_closed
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
  have lower : 2 ≤ D.degree y := by
    have := nonneighbors_lt small D tri free y
    rw [degree_compl,n] at this
    omega
  have upper : D.degree y ≤ 3 := (low w).trans (by omega)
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
  rcases (show D.degree y = 2 ∨ D.degree y = 3 by omega) with d | d
  · have sz : B.card = 17 := by omega
    have bound := seventeen_upper K ((Fintype.card_coe B).trans sz) kt kf
    obtain ⟨J,S,hs,miss,big⟩ := two V I D y M n num tri free lb ub d low top ⟨sz,kt,kf,bound⟩ maximal sizes column
    have := lim J S hs miss
    omega
  · have reg (h : D.edgeFinset.card = 49) :=
      tight_columns D M n num h (sizes h) (fun i => (maximal i).1) (fun a => (column a).2)
    obtain ⟨w,dw,good⟩ := pivot_three D n tri free ub reg (fun a => d ▸ low a) ⟨y,d⟩
    have move := top w (dw.trans d.symm)
    change D.edgeFinset.card ≤ 37 + weight w at good
    have bound : K.edgeFinset.card ≤ 37 := by omega
    have sz : B.card = 16 := by omega
    have cap (e : D.edgeFinset.card = 49) : K.edgeFinset.card ≤ 36 := by
      have w : 13 ≤ weight y := strong e y d
      omega
    have linked (e : K.edgeFinset.card = 37) (a : V) (da : D.degree a = 3) :
        ∃ b, D.Adj a b ∧ D.degree b = 3 := by
      have small : D.edgeFinset.card ≤ 48 := by
        by_contra bad
        have := cap (by omega)
        omega
      have cut : weight a ≤ weight y := top a (da.trans d.symm)
      by_contra! bad
      have point (b : V) (hb : b ∈ D.neighborFinset a) : 4 ≤ D.degree b := by
        have := bad b ((D.mem_neighborFinset ..).mp hb)
        have := low b
        omega
      have q := sum_le_sum point
      rw [sum_const,card_neighborFinset_eq_degree,da] at q
      norm_num at q
      change 12 ≤ weight a at q
      omega
    obtain ⟨J,S,hs,miss,big⟩ := three V I D y M n num tri free lb ub d low top
      ⟨sz,kt,kf,bound,cap,linked⟩ maximal sizes column
    have := lim J S hs miss
    omega

theorem common_three (three : Middle) (G : SimpleGraph (Fin 28)) [DecidableRel G.Adj]
    (ht : G.CliqueFree 3) (hi : Gᶜ.CliqueFree 8) (reg : ∀ v, G.degree v = 7)
    (v w : Fin 28) (different : v ≠ w) :
    (G.neighborFinset v ∩ G.neighborFinset w).card ≤ 3 := by
  by_cases adj : G.Adj v w
  · have dis : Disjoint (G.neighborFinset v) (G.neighborFinset w) := by
      apply Finset.disjoint_left.mpr
      intro x hx hx'
      have h := (G.mem_neighborFinset ..).mp hx'
      exact G.isIndepSet_neighborSet_of_triangleFree ht v adj
        ((G.mem_neighborFinset ..).mp hx) h.ne h
    rw [Finset.disjoint_iff_inter_eq_empty.mp dis,card_empty]
    decide
  let N := G.neighborFinset v
  let B := Gᶜ.neighborFinset v
  let D := G.induce (B : Set (Fin 28))
  let A (i : N) := (univ : Finset B).filter fun x => G.Adj i.val x.val
  let y : B := ⟨w,(Gᶜ.mem_neighborFinset ..).mpr ⟨different,adj⟩⟩
  have nN : Fintype.card N = 7 := (Fintype.card_coe N).trans (reg v)
  have nB : Fintype.card B = 20 := by
    rw [Fintype.card_coe]
    change Gᶜ.degree v = 20
    rw [G.degree_compl, Fintype.card_fin,reg]
  have edges : D.edgeFinset.card = 49 := by
    have total := G.sum_degrees_eq_twice_card_edges
    have bal : D.edgeFinset.card + ∑ x ∈ G.neighborFinset v, G.degree x =
        G.edgeFinset.card := removed_eq G ht v
    simp [reg] at total bal
    omega
  obtain ⟨tri,free,rows,lim⟩ := neighborhood_data G v ht hi
  have column (x : B) : (univ.filter fun i => x ∈ A i).card + D.degree x ≤ 7 := by
    let J := (univ : Finset N).filter fun i => x ∈ A i
    have nc : Dᶜ.IsClique (D.neighborFinset x) := by
      intro a ha b hb ne
      exact ⟨ne,D.isIndepSet_neighborSet_of_triangleFree tri x
        ((D.mem_neighborFinset ..).mp ha) ((D.mem_neighborFinset ..).mp hb) ne⟩
    have h := lim J (D.neighborFinset x) nc (by
      intro i h
      apply Finset.disjoint_left.mpr
      intro z hz hz'
      have b := (D.mem_neighborFinset ..).mp hz'
      exact (rows i (mem_filter.mp h).2 hz b.ne).2 b)
    exact h
  have sixA (i : N) : (A i).card = 6 := by
    have t : (A i).card + 1 = G.degree i.val := row_card G ht v i
    rw [reg] at t
    omega

  obtain ⟨M,maximal,sizes,cols,bound⟩ := maximal_contacts D A nN tri free rows lim
  have six (e : D.edgeFinset.card = 49) (i : N) : (M i).card = 6 := by
    have h := sixA i
    have q := sizes i
    omega
  have low := at_least_four three D M nB nN tri free (by omega) (by omega) maximal six cols bound
    (fun _ => regular_weight G ht hi reg v) y
  let inc : N ↪ Fin 28 := Function.Embedding.subtype _
  let C := (univ : Finset N).filter fun i => y ∈ A i
  have sub : G.neighborFinset v ∩ G.neighborFinset w ⊆ C.map inc := by
    intro x hx
    obtain ⟨a,b⟩ := mem_inter.mp hx
    refine mem_map.mpr ⟨⟨x,a⟩,mem_filter.mpr ⟨mem_univ _,?_⟩,rfl⟩
    exact mem_filter.mpr ⟨mem_univ _,((G.mem_neighborFinset ..).mp b).symm⟩
  have bound := card_le_card sub
  rw [card_map] at bound
  have cap : C.card + D.degree y ≤ 7 := column y
  omega


#print axioms common_three
end Sixteen
