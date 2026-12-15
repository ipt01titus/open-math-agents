import Charged

/-! Adapt NextRoot.light and single_gap to clean roots and either edge count. -/
open Finset SimpleGraph RamseyNumbers NextRoot RootCount
open OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2
namespace CleanRoot
variable {G : SimpleGraph W} [DecidableRel G.Adj]

theorem allowed (solve : Below36)
    (ht : G.CliqueFree 3) (hi : Gᶜ.CliqueFree 8) {v : W} (cv : clean G v)
    (edge : rest G v = 48 ∨ rest G v = 49) :
    let B := Gᶜ.neighborFinset v
    let D := G.induce (B : Set W)
    ∀ w, D.degree w = 3 → (∑ z ∈ D.neighborFinset w, D.degree z) + 36 ≤ D.edgeFinset.card := by
  intro B D w dw
  have edges : D.edgeFinset.card = 48 ∨ D.edgeFinset.card = 49 := edge
  let N := G.neighborFinset v
  let A (i : N) := (univ : Finset B).filter fun x => G.Adj i.val x.val
  have nN : Fintype.card N = 7 := (Fintype.card_coe N).trans cv.1
  have nB : Fintype.card B = 20 := by
    rw [Fintype.card_coe]
    change Gᶜ.degree v = 20
    rw [G.degree_compl, show Fintype.card W = 28 from rfl, cv.1]
  obtain ⟨tri,free,rows,lim⟩ := neighborhood_data G v ht hi
  have sixA (i : N) : (A i).card = 6 := by
    have t : (A i).card + 1 = G.degree i.val := row_any G ht v i
    rw [cv.2 i i.property] at t
    omega
  obtain ⟨M,maximal,sizes,cols,bound⟩ := maximal_contacts D A nN tri free rows lim
  have six (i : N) : (M i).card = 6 := by
    have h := sixA i
    have q := sizes i
    omega
  have lower (x : B) : 3 ≤ D.degree x :=
    TwoContacts.Kernel.row_degree D x A nB nN tri free rows lim
  by_contra! high
  let L := univ.filter (fun x : B => D.degree x = 3)
  let weight (x : B) := ∑ z ∈ D.neighborFinset x, D.degree z
  obtain ⟨y,hy,best⟩ := Finset.exists_max_image L weight ⟨w,mem_filter.mpr ⟨mem_univ _,dw⟩⟩
  have dy := (mem_filter.mp hy).2
  have top (x : B) (hx : D.degree x = D.degree y) : weight x ≤ weight y :=
    best x (mem_filter.mpr ⟨mem_univ _,hx.trans dy⟩)
  have large : D.edgeFinset.card < weight y + 36 :=
    lt_of_lt_of_le high (Nat.add_le_add_right (top w (dw.trans dy.symm)) 36)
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
  obtain ⟨J,S,hs,miss,big⟩ := solve B N D y M nB nN tri free (by omega) (by omega) dy
    (fun x => dy.symm ▸ lower x) top ⟨card,kt,kf,h⟩ maximal (fun _ => six) cols
  have := bound J S hs miss
  omega


theorem lights (solve : Below36) (ht : G.CliqueFree 3) (hi : Gᶜ.CliqueFree 8)
    {k : ℕ} (size : G.edgeFinset.card = k + 85) (hk : k = 12 ∨ k = 13) :
    Light G k := by
  intro v cv w anti small
  let B := Gᶜ.neighborFinset v
  let D := G.induce (B : Set W)
  let y : B := ⟨w,(Gᶜ.mem_neighborFinset ..).mpr anti⟩
  let f : B ↪ W := Function.Embedding.subtype _
  have pair (a : B) : Gᶜ.Adj v a.val := (Gᶜ.mem_neighborFinset ..).mp a.property
  have image (a : B) : priv G a.val v = (D.neighborFinset a).map f := by
    ext z
    constructor
    · intro hz
      obtain ⟨adj,miss⟩ := mem_sdiff.mp hz
      have az := (G.mem_neighborFinset ..).mp adj
      have bz : z ∈ B := (Gᶜ.mem_neighborFinset ..).mpr
        ⟨fun eq => (pair a).2 (eq.symm ▸ az.symm),fun e => miss ((G.mem_neighborFinset ..).mpr e)⟩
      exact mem_map.mpr ⟨⟨z,bz⟩,(D.mem_neighborFinset ..).mpr az,rfl⟩
    · intro hz
      obtain ⟨i,m,rfl⟩ := mem_map.mp hz
      exact mem_sdiff.mpr ⟨(G.mem_neighborFinset ..).mpr ((D.mem_neighborFinset ..).mp m),
        fun e => (pair i).2 ((G.mem_neighborFinset ..).mp e)⟩
  have deg (a : B) : (priv G a.val v).card = D.degree a := by
    rw [image,card_map,card_neighborFinset_eq_degree]
  have dy : D.degree y = 3 := (deg y).symm.trans small
  have m : D.edgeFinset.card = k + 36 := by
    change rest G v = _
    have t := balance G ht hi v
    rw [cv.1,load_zero cv.2] at t
    omega
  have b : (∑ z ∈ D.neighborFinset y, D.degree z) + 36 ≤ D.edgeFinset.card :=
    allowed solve ht hi cv (show D.edgeFinset.card = 48 ∨ D.edgeFinset.card = 49 by omega) y dy
  change (∑ z ∈ priv G y.val v, (priv G z v).card) ≤ k
  rw [image,sum_map]
  apply le_trans (le_of_eq (sum_congr rfl fun z _ => deg z))
  rw [m] at b
  exact Nat.le_of_add_le_add_right b

#print axioms lights
end CleanRoot
