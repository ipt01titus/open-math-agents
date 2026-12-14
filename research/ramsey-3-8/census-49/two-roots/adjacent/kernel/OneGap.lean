import Reroot

/-! A weight of at most 13 permits at most one missing edge. -/
namespace NextRoot
open SimpleGraph Finset
variable {W : Type} [Fintype W] [DecidableEq W] {G : SimpleGraph W} [DecidableRel G.Adj]

omit [Fintype W] in
lemma unique_hole {I : Type} [DecidableEq I] (X : Finset W) (Y : Finset I)
    (S : I → Finset W) (d : I → ℕ) (sx : X.card = 3) (sy : Y.card = 3)
    (sum : ∀ i, d i + (S i).card = 7) (sub : ∀ i ∈ Y, S i ⊆ X)
    (weight : (∑ i ∈ Y, d i) ≤ 13)
    {a : W} (ha : a ∈ X) {z : I} (hz : z ∈ Y) (az : a ∉ S z)
    {i : W} (h : i ∈ X) {k : I} (hk : k ∈ Y) (absent : i ∉ S k) :
    i = a ∧ k = z := by
  have low (u : I) (hu : u ∈ Y) : 4 ≤ d u := by
    have := card_le_card (sub u hu)
    have := sum u
    omega
  have inc : S z ⊆ X.erase a := by
    intro i h
    exact mem_erase.mpr ⟨fun e => az (e ▸ h),sub z hz h⟩
  have size : (X.erase a).card = 2 := by rw [card_erase_of_mem ha,sx]
  have small := card_le_card inc
  have zd := sum z
  let T := Y.erase z
  have tcard : T.card = 2 := by unfold T; rw [card_erase_of_mem hz,sy]
  have hlow (i : I) (h : i ∈ T) : 4 ≤ d i := low i (mem_erase.mp h).2
  have lb := sum_le_sum hlow
  rw [sum_const,tcard] at lb
  norm_num at lb
  have bal : (∑ i ∈ T, d i) + d z ≤ 13 :=
    (sum_erase_add _ d hz).trans_le weight
  have tight : S z = X.erase a := eq_of_subset_of_card_le inc (by omega)
  by_cases eq : k = z
  · subst k
    refine ⟨?_,rfl⟩
    by_contra ne
    exact absent (tight.symm ▸ mem_erase.mpr ⟨ne,h⟩)
  have here : k ∈ T := mem_erase.mpr ⟨eq,hk⟩
  have cc := sum k
  have lt : (S k).card < X.card :=
    card_lt_card ⟨sub k hk,fun h' => absent (h' h)⟩
  have bad := sum_lt_sum hlow ⟨k,here,by omega⟩
  rw [sum_const,tcard] at bad
  norm_num at bad
  omega

set_option maxHeartbeats 500000 in
theorem single_gap (solve : SplitThree) (order : Fintype.card W = 28)
    (ht : G.CliqueFree 3) (hi : Gᶜ.CliqueFree 8) (reg : ∀ a, G.degree a = 7) : Close G := by
  intro v w diff three
  have anti : Gᶜ.Adj v w := by
    refine ⟨diff,?_⟩
    intro e
    have eq : priv G v w = G.neighborFinset v := by
      apply Finset.Subset.antisymm sdiff_subset
      intro i h
      refine mem_sdiff.mpr ⟨h,fun q => ?_⟩
      exact stable ht v ((G.mem_neighborFinset ..).mpr e) h ((G.mem_neighborFinset ..).mp q)
    rw [eq,card_neighborFinset_eq_degree,reg] at three
    contradiction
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
  let X := priv G v y.val
  let S (a : B) := G.neighborFinset a.val ∩ G.neighborFinset v
  have sum (a : B) : D.degree a + (S a).card = 7 := by
    rw [← deg]
    exact (card_sdiff_add_card_inter (G.neighborFinset a.val) (G.neighborFinset v)).trans (reg a.val)
  have sx : X.card = 3 := three
  have dy : D.degree y = 3 := by
    have eq := card_sdiff_add_card_inter (G.neighborFinset v) (G.neighborFinset y.val)
    rw [inter_comm,card_neighborFinset_eq_degree,reg] at eq
    have sy := sum y
    unfold S at sy
    change (priv G v y.val).card = 3 at three
    unfold priv at three
    omega
  have sub (z : B) (hz : z ∈ D.neighborFinset y) : S z ⊆ X := by
    intro i hi'
    obtain ⟨zi,vi⟩ := mem_inter.mp hi'
    have yz : G.Adj y.val z.val := (D.mem_neighborFinset ..).mp hz
    refine mem_sdiff.mpr ⟨vi,fun yi => ?_⟩
    exact G.isIndepSet_neighborSet_of_triangleFree ht i ((G.mem_neighborFinset ..).mp yi).symm
      ((G.mem_neighborFinset ..).mp zi).symm yz.ne yz
  have weight : (∑ z ∈ D.neighborFinset y, D.degree z) ≤ 13 :=
    light solve order G ht hi reg v y dy
  have missing : ∃ a ∈ X, ∃ b ∈ priv G y.val v, ¬G.Adj a b := by
    by_contra! e
    exact no_rectangle density17 order ht hi reg v y.val anti sx ((deg y).trans dy) e
  obtain ⟨a,ha,b,hb,no⟩ := missing
  rw [image] at hb
  obtain ⟨z,hz,rfl⟩ := mem_map.mp hb
  have az : a ∉ S z := fun h => no ((G.mem_neighborFinset ..).mp (mem_inter.mp h).1).symm
  refine ⟨a,ha,f z,?_,no,?_⟩
  · change f z ∈ priv G y.val v
    rw [image]
    exact mem_map.mpr ⟨z,hz,rfl⟩
  intro i h j hj e
  change j ∈ priv G y.val v at hj
  rw [image] at hj
  obtain ⟨k,hk,rfl⟩ := mem_map.mp hj
  have absent : i ∉ S k := fun m => e ((G.mem_neighborFinset ..).mp (mem_inter.mp m).1).symm
  obtain ⟨eq,rfl⟩ := unique_hole X (D.neighborFinset y) S (fun x => D.degree x) sx
    ((D.card_neighborFinset_eq_degree y).trans dy) sum sub weight ha hz az h hk absent
  exact ⟨eq,rfl⟩

#print axioms single_gap
end NextRoot
