import Parent
import Mathlib.Tactic

/-! A 37-edge (3,6)-graph on 16 vertices has minimum degree three.
A pair of degree-three vertices leaves at least six vertices of
degree five outside the two closed neighbourhoods. -/
open Finset SimpleGraph RamseyNumbers
open OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2
namespace NextRoot

lemma max_five {W : Type} [Fintype W] [DecidableEq W]
    (K : SimpleGraph W) [DecidableRel K.Adj]
    (kt : K.CliqueFree 3) (kf : Kᶜ.CliqueFree 6) (u : W) : K.degree u ≤ 5 := by
  by_contra! h
  exact kf.mono h (K.neighborFinset u) ⟨by
    rw [coe_neighborFinset,isClique_compl]
    exact K.isIndepSet_neighborSet_of_triangleFree kt u,rfl⟩

lemma min_three {W : Type} [Fintype W] [DecidableEq W]
    (K : SimpleGraph W) [DecidableRel K.Adj]
    (n : Fintype.card W = 16) (kt : K.CliqueFree 3) (kf : Kᶜ.CliqueFree 6)
    (full : 37 ≤ K.edgeFinset.card) (v : W) : 3 ≤ K.degree v := by
  classical
  by_contra! low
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
  have cost := sum_le_sum (s := K.neighborFinset v) (fun u _ => max_five K kt kf u)
  rw [sum_const,card_neighborFinset_eq_degree] at cost
  norm_num at small cost
  have cut : H.edgeFinset.card + (∑ u ∈ K.neighborFinset v, K.degree u) =
      K.edgeFinset.card := removed_eq K kt v
  omega

lemma candidates {W : Type} [Fintype W] [DecidableEq W]
    (K : SimpleGraph W) [DecidableRel K.Adj]
    (n : Fintype.card W = 16) (kt : K.CliqueFree 3) (kf : Kᶜ.CliqueFree 6)
    (full : 37 ≤ K.edgeFinset.card) (X : Finset W)
    (sx : X.card = 2) (dx : ∀ x ∈ X, K.degree x = 3) :
    ∃ T : Finset W, 6 ≤ T.card ∧
      ∀ t ∈ T, t ∉ X ∧ K.degree t = 5 ∧ ∀ x ∈ X, ¬ K.Adj t x := by
  let H := univ.filter fun x => K.degree x = 5
  have each (x : W) : K.degree x + (if x ∈ X then 1 else 0 : ℕ) ≤
      4 + (if x ∈ H then 1 else 0 : ℕ) := by
    have := max_five K kt kf x
    by_cases h : x ∈ X
    · simp [h,dx x h]
    · simp [h,H]
      split <;> omega
  have total := sum_le_sum (s := univ) (fun x _ => each x)
  simp only [sum_add_distrib,K.sum_degrees_eq_twice_card_edges,Finset.sum_boole,
    Nat.cast_id,sum_const,nsmul_eq_mul,card_univ,n] at total
  have ex (Z : Finset W) : univ.filter (fun x => x ∈ Z) = Z := by ext; simp
  rw [ex,ex,sx] at total
  let U := X.biUnion (fun x => K.neighborFinset x)
  have few : U.card ≤ 6 := calc
    _ ≤ ∑ x ∈ X, (K.neighborFinset x).card := card_biUnion_le
    _ = ∑ _x ∈ X, 3 := sum_congr rfl (fun x hx => dx x hx)
    _ = 6 := by simp [sx]
  refine ⟨H \ U,?_,?_⟩
  · have := card_sdiff_add_card_inter H U
    have := card_le_card (show H ∩ U ⊆ U from inter_subset_right)
    omega
  intro t ht
  obtain ⟨hi,out⟩ := mem_sdiff.mp ht
  refine ⟨fun hx => absurd ((dx t hx).symm.trans (mem_filter.mp hi).2) (by decide : (3:ℕ) ≠ 5),(mem_filter.mp hi).2,?_⟩
  intro x hx e
  exact out (mem_biUnion.mpr ⟨x,hx,(K.mem_neighborFinset ..).mpr e.symm⟩)

lemma spread_four {W : Type} [Fintype W] [DecidableEq W]
    (D : SimpleGraph W) (tri : D.CliqueFree 3) (free : Dᶜ.CliqueFree 7)
    (A T : Finset W) (sa : A.card = 4) (ia : Dᶜ.IsClique A)
    (st : 6 ≤ T.card) (far : ∀ x ∈ A, ∀ t ∈ T, Dᶜ.Adj x t) : False := by
  obtain ⟨f,hf⟩ := Function.Embedding.exists_of_card_le_finset
    (α := Fin 6) (s := T) (by simpa using st)
  let inc : D.comap f ↪g D := SimpleGraph.Embedding.comap f D
  apply six_works (D.comap f)
  refine ⟨tri.comap inc.isContained,?_⟩
  intro S h
  have sub (x : W) (hx : x ∈ S.map f) : x ∈ T := by
    obtain ⟨i,_,rfl⟩ := mem_map.mp hx
    exact hf ⟨i,rfl⟩
  have dis : Disjoint A (S.map f) := Finset.disjoint_left.mpr
    fun x hx hy => (far x hx x (sub x hy)).ne rfl
  apply free (A ∪ S.map f)
  refine ⟨?_,by rw [card_union_of_disjoint dis,card_map,sa,h.2]⟩
  intro a ha b hb ne
  rcases mem_union.mp ha with ha|ha <;> rcases mem_union.mp hb with hb|hb
  · exact ia ha hb ne
  · exact far a ha b (sub b hb)
  · exact (far b hb a (sub a ha)).symm
  · obtain ⟨i,hi,rfl⟩ := mem_map.mp ha
    obtain ⟨j,hj,rfl⟩ := mem_map.mp hb
    exact ⟨ne,(h.1 hi hj (fun e => ne (congrArg f e))).2⟩

#print axioms min_three
#print axioms candidates
#print axioms spread_four
end NextRoot
