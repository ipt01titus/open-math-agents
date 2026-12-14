import Split

/-! In a nonregular core on the 36-edge boundary no two degree-three
vertices can share a neighbour. -/
open Finset SimpleGraph RamseyNumbers
open OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2
namespace NextRoot

lemma heavy_two {W : Type} [Fintype W] [DecidableEq W]
    (K : SimpleGraph W) [DecidableRel K.Adj]
    (n : Fintype.card W = 16) (kt : K.CliqueFree 3) (kf : Kᶜ.CliqueFree 6)
    (full : 36 ≤ K.edgeFinset.card) (v : W) (low : K.degree v ≤ 2) :
    10 ≤ ∑ u ∈ K.neighborFinset v, K.degree u := by
  classical
  let B := Kᶜ.neighborFinset v
  let H := K.induce (B : Set W)
  have c : B.card = 13 := by
    have := nonneighbors_lt fourteen_works K kt kf v
    change Kᶜ.degree v = 13
    rw [degree_compl,n] at this ⊢
    omega
  have order : Fintype.card ↥(B : Set W) = 13 := (Fintype.card_coe B).trans c
  let f : B ↪ W := Function.Embedding.subtype _
  let inc : H ↪g K := SimpleGraph.Embedding.comap f K
  have tri : H.CliqueFree 3 := kt.comap inc.isContained
  have free : Hᶜ.CliqueFree 5 := by
    intro S h
    have lift : Kᶜ.IsNClique 5 (S.map f) := by
      refine ⟨?_,(card_map _).trans h.2⟩
      intro a ha b hb ne
      obtain ⟨i,hi,rfl⟩ := mem_map.mp ha
      obtain ⟨j,hj,rfl⟩ := mem_map.mp hb
      exact ⟨ne,(h.1 hi hj (fun e => ne (congrArg f e))).2⟩
    apply kf _ (lift.insert (a:=v) ?_)
    intro z hz
    obtain ⟨i,_,rfl⟩ := mem_map.mp hz
    exact (Kᶜ.mem_neighborFinset ..).mp i.property
  have max4 (x : ↥(B : Set W)) : H.degree x ≤ 4 := by
    by_contra! bad
    exact free.mono bad (H.neighborFinset x) ⟨by
      intro a ha b hb ne
      exact ⟨ne,H.isIndepSet_neighborSet_of_triangleFree tri x
        ((H.mem_neighborFinset ..).mp ha) ((H.mem_neighborFinset ..).mp hb) ne⟩,rfl⟩
  have small := sum_le_sum (s := univ) (fun x _ => max4 x)
  rw [H.sum_degrees_eq_twice_card_edges,sum_const,card_univ,order] at small
  norm_num at small
  have cut : H.edgeFinset.card + (∑ u ∈ K.neighborFinset v, K.degree u) =
      K.edgeFinset.card := removed_eq K kt v
  omega

theorem no_sharing {W : Type} [Fintype W] [DecidableEq W]
    (D : SimpleGraph W) [DecidableRel D.Adj]
    (n : Fintype.card W = 20) (tri : D.CliqueFree 3) (free : Dᶜ.CliqueFree 7)
    (m : D.edgeFinset.card ≤ 48)
    (mn : ∀ x, 3 ≤ D.degree x)
    (cost : ∀ x, D.degree x = 3 →
      (∑ z ∈ D.neighborFinset x, D.degree z) + 36 ≤ D.edgeFinset.card)
    (x y : W) (dx : D.degree x = 3) (dy : D.degree y = 3) (ne : x ≠ y)
    (z : W) (xz : D.Adj x z) (yz : D.Adj y z) : False := by
  have apart : Dᶜ.Adj y x :=
    ⟨ne.symm,D.isIndepSet_neighborSet_of_triangleFree tri z yz.symm xz.symm ne.symm⟩
  let B := Dᶜ.neighborFinset y
  let K := D.induce (B : Set W)
  let a : B := ⟨x,(Dᶜ.mem_neighborFinset ..).mpr apart⟩
  let f : B ↪ W := Function.Embedding.subtype _
  have sz : Fintype.card ↥(B : Set W) = 16 := by
    change Fintype.card B = 16
    rw [Fintype.card_coe]
    change Dᶜ.degree y = 16
    rw [degree_compl,n,dy]
  let inc : K ↪g D := SimpleGraph.Embedding.comap f D
  have kt : K.CliqueFree 3 := tri.comap inc.isContained
  have kf : Kᶜ.CliqueFree 6 := by
    intro S h
    have lifted : Dᶜ.IsNClique 6 (S.map f) := by
      refine ⟨?_,(card_map _).trans h.2⟩
      intro i hi j hj diff
      obtain ⟨p,hp,rfl⟩ := mem_map.mp hi
      obtain ⟨q,hq,rfl⟩ := mem_map.mp hj
      exact ⟨diff,(h.1 hp hq (fun e => diff (congrArg f e))).2⟩
    apply free _ (lifted.insert (a:=y) ?_)
    intro i hi
    obtain ⟨p,_,rfl⟩ := mem_map.mp hi
    exact (Dᶜ.mem_neighborFinset ..).mp p.property
  have lower : 36 ≤ K.edgeFinset.card := by
    have eq : K.edgeFinset.card + (∑ i ∈ D.neighborFinset y, D.degree i) = D.edgeFinset.card :=
      removed_eq D tri y
    have := cost y dy
    omega
  have sub (b : B) : (K.neighborFinset b).map f ⊆ D.neighborFinset (f b) := by
    intro k hk
    obtain ⟨i,hi,rfl⟩ := mem_map.mp hk
    exact (D.mem_neighborFinset ..).mpr ((K.mem_neighborFinset ..).mp hi)
  have bigger (b : B) (_ : b ∈ K.neighborFinset a) : K.degree b ≤ D.degree (f b) := by
    have h := card_le_card (sub b)
    rwa [card_map,card_neighborFinset_eq_degree,card_neighborFinset_eq_degree] at h
  have nz : z ∉ (K.neighborFinset a).map f := by
    intro h
    obtain ⟨b,_,rfl⟩ := mem_map.mp h
    exact ((Dᶜ.mem_neighborFinset ..).mp b.property).2 yz
  have inc' : insert z ((K.neighborFinset a).map f) ⊆ D.neighborFinset x :=
    insert_subset_iff.mpr ⟨(D.mem_neighborFinset ..).mpr xz,sub a⟩
  have low := card_le_card inc'
  rw [card_insert_of_notMem nz,card_map,card_neighborFinset_eq_degree,card_neighborFinset_eq_degree,dx] at low
  have heavy := (heavy_two K sz kt kf lower a (by omega)).trans (sum_le_sum bigger)
  have bound := Finset.sum_le_sum_of_subset (f:=fun t => D.degree t) inc'
  rw [sum_insert nz,sum_map] at bound
  have both : D.degree z + 10 ≤ ∑ u ∈ D.neighborFinset x, D.degree u :=
    (Nat.add_le_add_left heavy (D.degree z)).trans bound
  have := cost x dx
  have := mn z
  omega

#print axioms no_sharing
end NextRoot
