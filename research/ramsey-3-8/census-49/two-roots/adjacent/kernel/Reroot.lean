import Exact
import Switch

/-! A regular 20-vertex core only needs 16-vertex seeds with at most
35 edges once we are free to change the first root. -/
open Finset SimpleGraph RamseyNumbers
open OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2
namespace NextRoot

def SplitThree : Prop :=
  ∀ (V I : Type) [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
    (D : SimpleGraph V) [DecidableRel D.Adj] (y : V) (M : I → Finset V),
    Fintype.card V = 20 → Fintype.card I = 7 →
    D.CliqueFree 3 → Dᶜ.CliqueFree 7 → 42 ≤ D.edgeFinset.card → D.edgeFinset.card ≤ 49 →
    D.degree y = 3 → (∀ u, D.degree y ≤ D.degree u) →
    (∀ u, D.degree u = D.degree y →
      (∑ z ∈ D.neighborFinset u, D.degree z) ≤ ∑ z ∈ D.neighborFinset y, D.degree z) →
    (let B := Dᶜ.neighborFinset y
     let K := D.induce (B : Set V)
     B.card = 16 ∧ K.CliqueFree 3 ∧ Kᶜ.CliqueFree 6 ∧ K.edgeFinset.card ≤ 36 ∧
       (D.edgeFinset.card = 49 → K.edgeFinset.card ≤ 35)) →
    (∀ i, Maximal (fun U : Finset V => Dᶜ.IsClique U) (M i)) →
    (D.edgeFinset.card = 49 → ∀ i, (M i).card = 6) →
    (∀ x, 1 ≤ (univ.filter fun i => x ∈ M i).card ∧
      (univ.filter fun i => x ∈ M i).card + D.degree x ≤ 7) →
    ∃ (J : Finset I) (S : Finset V), Dᶜ.IsClique S ∧
      (∀ a ∈ J, Disjoint (M a) S) ∧ 8 ≤ J.card + S.card


theorem light (solve : SplitThree) {W : Type} [Fintype W] [DecidableEq W]
    (order : Fintype.card W = 28) (G : SimpleGraph W) [DecidableRel G.Adj]
    (ht : G.CliqueFree 3) (hi : Gᶜ.CliqueFree 8) (reg : ∀ z, G.degree z = 7)
    (v : W) :
    let B := Gᶜ.neighborFinset v
    let D := G.induce (B : Set W)
    ∀ w, D.degree w = 3 → (∑ z ∈ D.neighborFinset w, D.degree z) ≤ 13 := by
  intro B D w dw
  let N := G.neighborFinset v
  let A (i : N) := (univ : Finset B).filter fun x => G.Adj i.val x.val
  have nN : Fintype.card N = 7 := (Fintype.card_coe N).trans (reg v)
  have nB : Fintype.card B = 20 := by
    rw [Fintype.card_coe]
    change Gᶜ.degree v = 20
    rw [G.degree_compl, order,reg]
  have edges : D.edgeFinset.card = 49 := by
    have total := G.sum_degrees_eq_twice_card_edges
    have bal : D.edgeFinset.card + ∑ x ∈ G.neighborFinset v, G.degree x =
        G.edgeFinset.card := removed_eq G ht v
    simp [reg,order] at total bal
    omega
  obtain ⟨tri,free,rows,lim⟩ := neighborhood_data G v ht hi
  have sixA (i : N) : (A i).card = 6 := by
    have t : (A i).card + 1 = G.degree i.val := row_any G ht v i
    rw [reg] at t
    omega
  obtain ⟨M,maximal,sizes,cols,bound⟩ := maximal_contacts D A nN tri free rows lim
  have six (_ : D.edgeFinset.card = 49) (i : N) : (M i).card = 6 := by
    have h := sixA i
    have q := sizes i
    omega
  have lower (x : B) : 3 ≤ D.degree x := degree_at_least_three density17 D x M nB nN tri free
    edges (fun i => (maximal i).1) (six edges) (fun z => (cols z).2)
  by_contra! high
  let L := univ.filter (fun x : B => D.degree x = 3)
  let weight (x : B) := ∑ z ∈ D.neighborFinset x, D.degree z
  obtain ⟨y,hy,best⟩ := Finset.exists_max_image L weight ⟨w,mem_filter.mpr ⟨mem_univ _,dw⟩⟩
  have dy := (mem_filter.mp hy).2
  have top (x : B) (hx : D.degree x = D.degree y) : weight x ≤ weight y :=
    best x (mem_filter.mpr ⟨mem_univ _,hx.trans dy⟩)
  have large : 14 ≤ weight y := le_trans high (top w (dw.trans dy.symm))
  let C := Dᶜ.neighborFinset y
  let K := D.induce (C : Set B)
  have card : C.card = 16 := by
    change Dᶜ.degree y = _
    rw [degree_compl,show Fintype.card ↥(B : Set W) = 20 from nB,dy]
  let f : C ↪ B := Function.Embedding.subtype _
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
  have h : K.edgeFinset.card ≤ 35 := by omega
  obtain ⟨J,S,hs,miss,big⟩ := solve B N D y M nB nN tri free (by omega) edges.le dy
    (fun x => dy.symm ▸ lower x) top ⟨card,kt,kf,h.trans (by decide),fun _ => h⟩ maximal six cols
  have := bound J S hs miss
  omega

#print axioms light
end NextRoot
