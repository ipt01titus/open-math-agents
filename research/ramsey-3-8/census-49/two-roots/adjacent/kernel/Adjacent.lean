import SixCandidates

/-! Exclusion of adjacent degree-three vertices on the 37-edge layer. -/
open Finset SimpleGraph RamseyNumbers
open OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2
namespace NextRoot

lemma isolated_cap {W : Type} [Fintype W] [DecidableEq W]
    (D : SimpleGraph W) [DecidableRel D.Adj]
    (tri : D.CliqueFree 3) (free : Dᶜ.CliqueFree 7)
    (x t : W) (far : ¬ D.Adj t x) (none : ∀ z, D.Adj x z → ¬ D.Adj t z) :
    D.degree t ≤ 5 := by
  by_contra! big
  have nx : x ∉ D.neighborFinset t := fun h => far ((D.mem_neighborFinset ..).mp h)
  have c : 7 ≤ (insert x (D.neighborFinset t)).card := by
    rw [card_insert_of_notMem nx,card_neighborFinset_eq_degree]
    omega
  apply free.mono c _
  refine ⟨?_,rfl⟩
  have stable : Dᶜ.IsClique (D.neighborFinset t) := by
    rw [coe_neighborFinset,isClique_compl]
    exact D.isIndepSet_neighborSet_of_triangleFree tri t
  rw [coe_insert]
  apply stable.insert
  intro z hz ne
  exact ⟨ne,fun xz => none z xz ((D.mem_neighborFinset ..).mp hz)⟩

set_option maxHeartbeats 1600000 in
theorem adjacent {W : Type} [Fintype W] [DecidableEq W]
    (D : SimpleGraph W) [DecidableRel D.Adj]
    (tri : D.CliqueFree 3) (free : Dᶜ.CliqueFree 7)
    (y x : W) (dy : D.degree y = 3) (dx : D.degree x = 3) (yx : D.Adj y x)
    (cheap : (∑ z ∈ D.neighborFinset x, D.degree z) ≤ 11) :
    let B := Dᶜ.neighborFinset y
    let K := D.induce (B : Set W)
    B.card = 16 → K.CliqueFree 3 → Kᶜ.CliqueFree 6 → 37 ≤ K.edgeFinset.card → False := by
  intro B K sz kt kf full
  let f : ↥(B : Set W) ↪ W := Function.Embedding.subtype _
  let X := (univ : Finset ↥(B : Set W)).filter fun a => D.Adj x (f a)
  let Y := (D.neighborFinset y).erase x
  have n : Fintype.card ↥(B : Set W) = 16 := (Fintype.card_coe B).trans sz
  have anti (a : ↥(B : Set W)) : Dᶜ.Adj y (f a) := (Dᶜ.mem_neighborFinset ..).mp a.property
  have out (a : ↥(B : Set W)) : f a ≠ x := fun h => (anti a).2 (h.symm ▸ yx)
  have xy (a : ↥(B : Set W)) (ha : a ∈ X) : D.Adj x (f a) := (mem_filter.mp ha).2
  have adjY (b : W) (hb : b ∈ Y) : D.Adj y b :=
    (D.mem_neighborFinset ..).mp (mem_erase.mp hb).2
  have eq : D.neighborFinset x = insert y (X.map f) := by
    ext z
    constructor
    · intro hz
      have xz := (D.mem_neighborFinset ..).mp hz
      by_cases e : z = y
      · exact mem_insert.mpr (.inl e)
      have bz : z ∈ B := (Dᶜ.mem_neighborFinset ..).mpr
        ⟨(Ne.symm e),D.isIndepSet_neighborSet_of_triangleFree tri x yx.symm xz (Ne.symm e)⟩
      exact mem_insert_of_mem (mem_map.mpr ⟨⟨z,bz⟩,mem_filter.mpr ⟨mem_univ _,xz⟩,rfl⟩)
    · intro h
      apply (D.mem_neighborFinset ..).mpr
      rcases mem_insert.mp h with rfl|h
      · exact yx.symm
      obtain ⟨a,ha,rfl⟩ := mem_map.mp h
      exact xy a ha
  have ny : y ∉ X.map f := by
    intro h
    obtain ⟨a,_,e⟩ := mem_map.mp h
    exact (anti a).ne e.symm
  have sx : X.card = 2 := by
    have e := congrArg Finset.card eq
    rw [card_neighborFinset_eq_degree,dx,card_insert_of_notMem ny,card_map] at e
    omega
  have sy : Y.card = 2 := by
    unfold Y
    rw [card_erase_of_mem ((D.mem_neighborFinset ..).mpr yx),card_neighborFinset_eq_degree,dy]
  have sub (a : ↥(B : Set W)) : (K.neighborFinset a).map f ⊆ D.neighborFinset (f a) := by
    intro z hz
    obtain ⟨b,hb,rfl⟩ := mem_map.mp hz
    exact (D.mem_neighborFinset ..).mpr ((K.mem_neighborFinset ..).mp hb)
  have subx (a : ↥(B : Set W)) (ha : a ∈ X) :
      insert x ((K.neighborFinset a).map f) ⊆ D.neighborFinset (f a) :=
    insert_subset_iff.mpr ⟨(D.mem_neighborFinset ..).mpr (xy a ha).symm,sub a⟩
  have cardx (a : ↥(B : Set W)) :
      (insert x ((K.neighborFinset a).map f)).card = K.degree a + 1 := by
    have miss : x ∉ (K.neighborFinset a).map f := by
      intro h
      obtain ⟨b,_,e⟩ := mem_map.mp h
      exact out b e
    rw [card_insert_of_notMem miss,card_map,card_neighborFinset_eq_degree]
  have grow (a : ↥(B : Set W)) (ha : a ∈ X) : K.degree a + 1 ≤ D.degree (f a) := by
    rw [← cardx]
    exact card_le_card (subx a ha)
  have lo (a : ↥(B : Set W)) (ha : a ∈ X) : 4 ≤ D.degree (f a) := by
    have := min_three K n kt kf full a
    have := grow a ha
    omega
  have four (a : ↥(B : Set W)) (ha : a ∈ X) : D.degree (f a) = 4 := by
    have al := lo a ha
    by_contra bad
    have l := sum_lt_sum lo ⟨a,ha,by omega⟩
    rw [sum_const,sx] at l
    norm_num at l
    rw [eq,sum_insert ny,dy,sum_map] at cheap
    omega
  have three (a : ↥(B : Set W)) (ha : a ∈ X) : K.degree a = 3 := by
    have := min_three K n kt kf full a
    have := grow a ha
    have := four a ha
    omega
  have noY (a : ↥(B : Set W)) (ha : a ∈ X) (b : W) (hb : b ∈ Y) :
      Dᶜ.Adj (f a) b := by
    have e : insert x ((K.neighborFinset a).map f) = D.neighborFinset (f a) := by
      apply eq_of_subset_of_card_le (subx a ha)
      rw [cardx,three a ha,card_neighborFinset_eq_degree,four a ha]
    refine ⟨fun h => (anti a).2 (h.symm ▸ adjY b hb),fun ab => ?_⟩
    have m := (D.mem_neighborFinset ..).mpr ab
    rw [← e] at m
    obtain ⟨c,_,ec⟩ := mem_map.mp ((mem_insert.mp m).resolve_left (mem_erase.mp hb).1)
    exact (anti c).2 (ec.symm ▸ adjY b hb)
  obtain ⟨T,tall,good⟩ := candidates K n kt kf full X sx three
  have cut (t : ↥(B : Set W)) (ht : t ∈ T) :
      (K.neighborFinset t).map f = D.neighborFinset (f t) := by
    obtain ⟨outside,five,far⟩ := good t ht
    apply eq_of_subset_of_card_le (sub t)
    rw [card_map,card_neighborFinset_eq_degree,card_neighborFinset_eq_degree,five]
    apply isolated_cap D tri free x (f t)
    · exact fun h => outside (mem_filter.mpr ⟨mem_univ _,h.symm⟩)
    intro z xz
    have hz := (D.mem_neighborFinset ..).mpr xz
    rw [eq] at hz
    rcases mem_insert.mp hz with rfl|hz
    · exact fun e => (anti t).2 e.symm
    obtain ⟨a,ha,rfl⟩ := mem_map.mp hz
    exact far a ha
  have apart : Disjoint (X.map f) Y := by
    apply Finset.disjoint_left.mpr
    intro z hz hy
    obtain ⟨a,ha,rfl⟩ := mem_map.mp hz
    exact (anti a).2 (adjY _ hy)
  apply spread_four D tri free (X.map f ∪ Y) (T.map f)
  · rw [card_union_of_disjoint apart,card_map,sx,sy]
  · intro a ha b hb ne
    rcases mem_union.mp ha with ha|ha <;> rcases mem_union.mp hb with hb|hb
    · obtain ⟨i,hi,rfl⟩ := mem_map.mp ha
      obtain ⟨j,hj,rfl⟩ := mem_map.mp hb
      exact ⟨ne,D.isIndepSet_neighborSet_of_triangleFree tri x (xy i hi) (xy j hj) ne⟩
    · obtain ⟨i,hi,rfl⟩ := mem_map.mp ha
      exact noY i hi b hb
    · obtain ⟨j,hj,rfl⟩ := mem_map.mp hb
      exact (noY j hj a ha).symm
    · exact ⟨ne,D.isIndepSet_neighborSet_of_triangleFree tri y (adjY a ha) (adjY b hb) ne⟩
  · rwa [card_map]
  intro a ha z hz
  obtain ⟨t,ht,rfl⟩ := mem_map.mp hz
  rcases mem_union.mp ha with ha|ha
  · obtain ⟨i,hi,rfl⟩ := mem_map.mp ha
    exact ⟨fun e => (good t ht).1 ((f.injective e) ▸ hi),fun e => (good t ht).2.2 i hi e.symm⟩
  · refine ⟨fun h => (anti t).2 (h ▸ adjY _ ha),fun e => ?_⟩
    have m := (D.mem_neighborFinset ..).mpr e.symm
    rw [← cut t ht] at m
    obtain ⟨i,_,ei⟩ := mem_map.mp m
    exact (anti i).2 (ei.symm ▸ adjY _ ha)

#print axioms adjacent
end NextRoot
