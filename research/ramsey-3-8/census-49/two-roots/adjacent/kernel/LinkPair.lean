import Label
import PairDegree

/-! Turn the catalogue certificates into a contradiction on the full core. -/
namespace LastPair
open Finset SimpleGraph RamseyCensus Sixteen NextRoot
open OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2

set_option maxHeartbeats 2400000 in
theorem impossiblePair (check : Window Check 0 low.size)
    {W : Type} [Fintype W] [DecidableEq W]
    (D : SimpleGraph W) [DecidableRel D.Adj]
    (tri : D.CliqueFree 3) (free : Dᶜ.CliqueFree 7)
    (y x : W) (dy : D.degree y = 3) (dx : D.degree x = 3) (yx : D.Adj y x)
    (dx' : ∀ z, D.Adj x z → z ≠ y → D.degree z = 4)
    (dy' : ∀ z, D.Adj y z → z ≠ x → D.degree z = 4) :
    let B := Dᶜ.neighborFinset y
    let K := D.induce (B : Set W)
    B.card = 16 → K.CliqueFree 3 → Kᶜ.CliqueFree 6 → K.edgeFinset.card = 36 → False := by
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
  have four (a : ↥(B : Set W)) (ha : a ∈ X) : D.degree (f a) = 4 :=
    dx' _ (xy a ha) (anti a).ne.symm
  have ix : Kᶜ.IsClique X := by
    intro i hi j hj ne
    exact ⟨ne,fun e => D.isIndepSet_neighborSet_of_triangleFree tri x (xy i hi)
      (xy j hj) (f.injective.ne ne) e⟩
  have three := pairDegree K n kt kf X sx ix (fun a ha => by
    have := grow a ha
    have := four a ha
    omega)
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
  obtain ⟨g,e,i,j,p,rep,inds,cert⟩ := label check n kt kf full X sx three ix
  let m := e.toEmbedding.trans f
  have repD : ∀ u v, D.Adj (m u) (m v) ↔ edge g u v = true := rep
  have touches (u : V) : D.Adj x (m u) ↔ u = i ∨ u = j := by
    rw [← inds]
    simp only [X,mem_filter,mem_univ,true_and]
    rfl
  have miss (k : Fin 3) : e (p k) ∉ X := by
    intro h
    exact ((inds _).mp h).elim (cert.2 k).1 (cert.2 k).2.1
  have far (k : Fin 3) (a : ↥(B : Set W)) (ha : a ∈ X) : ¬K.Adj (e (p k)) a := by
    obtain ⟨u,rfl⟩ := e.surjective a
    intro adj
    have h := (rep _ _).mp adj
    rcases (inds _).mp ha with rfl|rfl
    · rw [(cert.2 k).2.2.1] at h
      contradiction
    rw [(cert.2 k).2.2.2.1] at h
    contradiction
  have noY' (k : Fin 3) (b : W) (hb : b ∈ Y) : ¬D.Adj b (m (p k)) := by
    have byy := (adjY b hb).symm
    have bn := (mem_erase.mp hb).1
    rcases (cert.2 k).2.2.2.2 with heavy|extra
    · let t := e (p k)
      have five : K.degree t = 5 := (LastPair.degree_eq rep (p k)).symm.trans heavy
      have cut : (K.neighborFinset t).map f = D.neighborFinset (f t) := by
        apply eq_of_subset_of_card_le (sub t)
        rw [card_map,card_neighborFinset_eq_degree,card_neighborFinset_eq_degree,five]
        apply isolated_cap D tri free x (f t)
        · exact fun h => miss k (mem_filter.mpr ⟨mem_univ _,h.symm⟩)
        intro z xz
        have hz := (D.mem_neighborFinset ..).mpr xz
        rw [eq] at hz
        rcases mem_insert.mp hz with rfl|hz
        · exact fun a => (anti t).2 a.symm
        obtain ⟨a,ha,rfl⟩ := mem_map.mp hz
        exact far k a ha
      intro adj
      have h : b ∈ D.neighborFinset (f t) := (D.mem_neighborFinset ..).mpr adj.symm
      rw [← cut] at h
      obtain ⟨a,_,ea⟩ := mem_map.mp h
      exact (anti a).2 (ea.symm ▸ adjY _ hb)
    have xb : Dᶜ.Adj x b := ⟨bn.symm,D.isIndepSet_neighborSet_of_triangleFree tri y yx
      (adjY b hb) bn.symm⟩
    apply avoid tri free repD x y b xb byy (dy' b (adjY b hb) bn)
      (fun u => anti (e u)) _ (fun u => out (e u)) touches extra
    intro z ne bz
    have yz : z ∈ B := (Dᶜ.mem_neighborFinset ..).mpr
      ⟨ne.symm,D.isIndepSet_neighborSet_of_triangleFree tri b byy bz ne.symm⟩
    obtain ⟨u,hu⟩ := e.surjective ⟨z,yz⟩
    exact ⟨u,congrArg f hu⟩
  let T : Fin 3 ↪ W := ⟨fun k => m (p k),by
    intro k l h
    by_contra ne
    exact (cert.1 k l ne).1 (m.injective h)⟩
  have st : Dᶜ.IsClique (univ.map T) := by
    intro a ha b hb ne
    obtain ⟨k,_,rfl⟩ := mem_map.mp ha
    obtain ⟨l,_,rfl⟩ := mem_map.mp hb
    refine ⟨ne,fun adj => ?_⟩
    have h := (repD (p k) (p l)).mp adj
    rw [(cert.1 k l (fun u => ne (congrArg T u))).2] at h
    contradiction
  have apart : Disjoint (X.map f) Y := by
    apply Finset.disjoint_left.mpr
    intro z hz hy
    obtain ⟨a,ha,rfl⟩ := mem_map.mp hz
    exact (anti a).2 (adjY _ hy)
  have sep (a : W) (ha : a ∈ X.map f ∪ Y) (z : W) (hz : z ∈ univ.map T) : Dᶜ.Adj a z := by
    obtain ⟨k,_,rfl⟩ := mem_map.mp hz
    rcases mem_union.mp ha with h|h
    · obtain ⟨u,hu,rfl⟩ := mem_map.mp h
      refine ⟨fun eq => miss k ((show u = e (p k) from f.injective eq) ▸ hu),?_⟩
      exact fun adj => far k u hu adj.symm
    exact ⟨fun eq => (anti (e (p k))).2 (eq ▸ adjY _ h),noY' k _ h⟩
  have disjoint : Disjoint (X.map f ∪ Y) (univ.map T) :=
    Finset.disjoint_left.mpr fun u hu h => (sep u hu u h).ne rfl
  apply free ((X.map f ∪ Y) ∪ univ.map T)
  refine ⟨?_,?_⟩
  · apply NextRoot.combine _ st (fun a ha z hz => (sep a ha z hz).2)
    intro a ha b hb ne
    rcases mem_union.mp ha with ha|ha <;> rcases mem_union.mp hb with hb|hb
    · obtain ⟨i,hi,rfl⟩ := mem_map.mp ha
      obtain ⟨j,hj,rfl⟩ := mem_map.mp hb
      exact ⟨ne,D.isIndepSet_neighborSet_of_triangleFree tri x (xy i hi) (xy j hj) ne⟩
    · obtain ⟨i,hi,rfl⟩ := mem_map.mp ha
      exact noY i hi b hb
    · obtain ⟨j,hj,rfl⟩ := mem_map.mp hb
      exact (noY j hj a ha).symm
    · exact ⟨ne,D.isIndepSet_neighborSet_of_triangleFree tri y (adjY a ha) (adjY b hb) ne⟩
  rw [card_union_of_disjoint disjoint,card_union_of_disjoint apart,card_map,card_map,sx,sy,
    card_univ,Fintype.card_fin]

#print axioms impossiblePair
end LastPair
