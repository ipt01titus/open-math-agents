import Sparse

/-! A third independent vertex can tighten the second-root bound.
The degree partition and the domination argument adapt pivot_four in
the parent reduction by @ipt01titus. -/
namespace Sixteen
open SimpleGraph Finset RamseyNumbers
open OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2

theorem spread {W : Type} [Fintype W] [DecidableEq W]
    (D : SimpleGraph W) [DecidableRel D.Adj]
    (order : Fintype.card W = 20) (tri : D.CliqueFree 3) (free : Dᶜ.CliqueFree 7)
    (L T : Finset W) (sub : T ⊆ L) (st : Dᶜ.IsClique T) (sz : T.card = 3)
    (small : ∀ v ∈ T, (D.neighborFinset v \ L).card ≤ 1) : 9 ≤ L.card := by
  classical
  by_contra! tiny
  let B := T.biUnion (fun v => D.neighborFinset v \ L)
  have bnd : B.card ≤ 3 := calc
    _ ≤ ∑ v ∈ T, (D.neighborFinset v \ L).card := card_biUnion_le
    _ ≤ ∑ _v ∈ T, 1 := sum_le_sum small
    _ = _ := by simp [sz]
  let R := univ \ (L ∪ B)
  have enough : 9 ≤ R.card := by
    have cap := card_union_le L B
    unfold R
    rw [card_sdiff_of_subset (subset_univ _),card_univ,order]
    omega
  obtain ⟨f,hf⟩ := Function.Embedding.exists_of_card_le_finset
    (α := Fin 9) (s := R) (by simpa using enough)
  let inc : D.comap f ↪g D := SimpleGraph.Embedding.comap f D
  apply nine_works (D.comap f)
  refine ⟨tri.comap inc.isContained,?_⟩
  intro S h
  have av (x : W) (hx : x ∈ S.map f) : x ∉ L ∪ B := by
    obtain ⟨i,_,rfl⟩ := mem_map.mp hx
    exact (mem_sdiff.mp (hf ⟨i,rfl⟩)).2
  have dis : Disjoint T (S.map f) := Finset.disjoint_left.mpr
    fun x h₁ h₂ => av x h₂ (mem_union_left _ (sub h₁))
  have cross (a b : W) (ha : a ∈ T) (hb : b ∈ S.map f) : ¬ D.Adj a b := by
    intro e
    exact av b hb (mem_union_right _ (mem_biUnion.mpr ⟨a,ha,mem_sdiff.mpr
      ⟨(D.mem_neighborFinset ..).mpr e,fun hL => av b hb (mem_union_left _ hL)⟩⟩))
  apply free (T ∪ S.map f)
  refine ⟨?_, by rw [card_union_of_disjoint dis,card_map,sz,h.2]⟩
  intro a ha b hb ne
  rcases mem_union.mp ha with ha|ha <;> rcases mem_union.mp hb with hb|hb
  · exact st ha hb ne
  · exact ⟨ne,cross a b ha hb⟩
  · exact ⟨ne,fun e => cross b a hb ha e.symm⟩
  · obtain ⟨i,hi,rfl⟩ := mem_map.mp ha
    obtain ⟨j,hj,rfl⟩ := mem_map.mp hb
    exact ⟨ne,(h.1 hi hj (fun e => ne (congrArg f e))).2⟩

theorem pivot_below_49 {V : Type} [Fintype V] [DecidableEq V]
    (D : SimpleGraph V) [DecidableRel D.Adj]
    (order : Fintype.card V = 20) (tri : D.CliqueFree 3) (free : Dᶜ.CliqueFree 7)
    (bound : D.edgeFinset.card ≤ 48)
    (lo : ∀ x, 4 ≤ D.degree x) (exists4 : ∃ x, D.degree x = 4) :
    ∃ x, D.degree x = 4 ∧
      D.edgeFinset.card ≤ 30 + ∑ z ∈ D.neighborFinset x, D.degree z := by
  classical
  by_contra! fail
  let L := univ.filter (fun x => D.degree x = 4)
  let U := univ.filter (fun x => D.degree x = 6)
  have low (x : V) : x ∈ L ↔ D.degree x = 4 := by simp [L]
  have high (x : V) : x ∈ U ↔ D.degree x = 6 := by simp [U]
  have cap (x : V) : D.degree x ≤ 6 := by
    by_contra! bad
    exact free.mono bad (D.neighborFinset x) ⟨by
      rw [coe_neighborFinset,isClique_compl]
      exact D.isIndepSet_neighborSet_of_triangleFree tri x, rfl⟩
  have bal : 2 * D.edgeFinset.card + L.card = 100 + U.card := by
    have eq (x : V) : D.degree x + (if D.degree x = 4 then 1 else 0 : ℕ) =
        5 + (if D.degree x = 6 then 1 else 0 : ℕ) := by
      have := lo x
      have := cap x
      split_ifs <;> omega
    have h := Finset.sum_congr (s₁ := (univ : Finset V)) (s₂ := univ) rfl (fun x _ => eq x)
    simp only [sum_add_distrib, D.sum_degrees_eq_twice_card_edges, sum_const, card_univ,
      order,nsmul_eq_mul,Nat.cast_id,Finset.sum_boole] at h
    exact h
  have many (x : V) (hx : x ∈ L) :
      3 ≤ (D.neighborFinset x ∩ L).card ∧
      47 ≤ D.edgeFinset.card ∧
      (D.edgeFinset.card = 47 → D.neighborFinset x ⊆ L) := by
    have dx := (low x).mp hx
    have count : (D.neighborFinset x).card = 4 := dx
    have point (z : V) : 5 ≤ D.degree z + (if D.degree z = 4 then 1 else 0 : ℕ) := by
      have := lo z
      split <;> omega
    have sum := sum_le_sum (s := D.neighborFinset x) (fun z _ => point z)
    have filter : (D.neighborFinset x).filter (fun z => D.degree z = 4) = D.neighborFinset x ∩ L := by
      ext z; simp [L]
    rw [sum_const,count,sum_add_distrib,Finset.sum_boole,filter] at sum
    norm_num at sum
    have le := card_le_card (inter_subset_left (s₁ := D.neighborFinset x) (s₂ := L))
    have no := fail x dx
    refine ⟨by omega,by omega,?_⟩
    intro tight
    have same := eq_of_subset_of_card_le (show D.neighborFinset x ∩ L ⊆ D.neighborFinset x from inter_subset_left) (by omega)
    exact same ▸ (show D.neighborFinset x ∩ L ⊆ L from inter_subset_right)
  have apart (x : V) (hx : x ∈ L) (u : V) (hu : u ∈ U) : ¬ D.Adj x u := by
    intro a
    have dx := (low x).mp hx
    have du := (high u).mp hu
    have mem := (D.mem_neighborFinset ..).mpr a
    have count : (D.neighborFinset x).card = 4 := dx
    have lower := sum_le_sum (s := (D.neighborFinset x).erase u) (fun z _ => lo z)
    rw [sum_const,card_erase_of_mem mem,count] at lower
    norm_num at lower
    have full := fail x dx
    rw [← add_sum_erase _ _ mem] at full
    omega
  obtain ⟨x,dx⟩ := exists4
  have hx := (low x).mpr dx
  let A := D.neighborFinset x ∩ L
  have big : 3 ≤ A.card := (many x hx).1
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < A.card by omega)
  have yx := (D.mem_neighborFinset ..).mp (mem_inter.mp hy).1
  have hyL := (mem_inter.mp hy).2
  have six : 6 ≤ L.card := by
    let B := D.neighborFinset y ∩ L
    have bigB : 3 ≤ B.card := (many y hyL).1
    have dis : Disjoint A B := by
      apply Finset.disjoint_left.mpr
      intro z hz h
      have a := (D.mem_neighborFinset ..).mp (mem_inter.mp hz).1
      have b := (D.mem_neighborFinset ..).mp (mem_inter.mp h).1
      exact D.isIndepSet_neighborSet_of_triangleFree tri x yx a b.ne b
    have inside : A ∪ B ⊆ L := union_subset inter_subset_right inter_subset_right
    have := card_le_card inside
    rw [card_union_of_disjoint dis] at this
    omega
  have thin (v : V) (hv : v ∈ L) : (D.neighborFinset v \ L).card ≤ 1 := by
    have c := card_sdiff_add_card_inter (D.neighborFinset v) L
    have d : (D.neighborFinset v).card = 4 := (low v).mp hv
    have := (many v hv).1
    omega
  obtain ⟨T,subT,cardT⟩ := Finset.exists_subset_card_eq big
  have toL : T ⊆ L := subT.trans inter_subset_right
  have stable : Dᶜ.IsClique T := by
    intro v hv w hw ne
    exact ⟨ne,D.isIndepSet_neighborSet_of_triangleFree tri x
      ((D.mem_neighborFinset ..).mp (mem_inter.mp (subT hv)).1)
      ((D.mem_neighborFinset ..).mp (mem_inter.mp (subT hw)).1) ne⟩
  have nine := spread D order tri free L T toL stable cardT (fun a ha => thin a (toL ha))
  have hit (u : V) (hu : u ∈ U) : ∃ z ∈ D.neighborFinset x \ L, D.Adj u z := by
    have du := (high u).mp hu
    have cl : Dᶜ.IsClique (D.neighborFinset u) := by
      rw [coe_neighborFinset,isClique_compl]
      exact D.isIndepSet_neighborSet_of_triangleFree tri u
    by_contra! miss
    have nx : x ∉ D.neighborFinset u := fun h =>
      apart x hx u hu ((D.mem_neighborFinset ..).mp h).symm
    apply free (insert x (D.neighborFinset u))
    refine ⟨?_,by rw [card_insert_of_notMem nx,card_neighborFinset_eq_degree,du]⟩
    rw [coe_insert]
    apply cl.insert
    intro z hz ne
    have uz := (D.mem_neighborFinset ..).mp hz
    refine ⟨ne,fun xz => ?_⟩
    exact miss z (mem_sdiff.mpr ⟨(D.mem_neighborFinset ..).mpr xz,
      fun l => apart z l u hu uz.symm⟩) uz
  have atLeast := (many x hx).2.1
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < U.card by omega)
  obtain ⟨z,hz,_⟩ := hit u hu
  have heavy : 48 ≤ D.edgeFinset.card := by
    by_contra h
    exact (mem_sdiff.mp hz).2 ((many x hx).2.2 (by omega) (mem_sdiff.mp hz).1)
  have small : (D.neighborFinset x \ L).card ≤ 1 := thin x hx
  have allU (w : V) (hw : w ∈ U) : D.Adj z w := by
    obtain ⟨t,ht,adj⟩ := hit w hw
    have e := card_le_one.mp small z hz t ht
    exact e.symm ▸ adj.symm
  have noMeet : Disjoint A U := by
    apply Finset.disjoint_left.mpr
    intro a ha hu
    have := (low a).mp (mem_inter.mp ha).2
    have := (high a).mp hu
    omega
  have unionCl : Dᶜ.IsClique (↑(A ∪ U : Finset V) : Set V) := by
    intro a ha b hb ne
    refine ⟨ne,?_⟩
    rcases mem_union.mp ha with ha | ha <;> rcases mem_union.mp hb with hb | hb
    · exact D.isIndepSet_neighborSet_of_triangleFree tri x
        ((D.mem_neighborFinset ..).mp (mem_inter.mp ha).1)
        ((D.mem_neighborFinset ..).mp (mem_inter.mp hb).1) ne
    · exact apart a (mem_inter.mp ha).2 b hb
    · exact fun h => apart b (mem_inter.mp hb).2 a ha h.symm
    · exact D.isIndepSet_neighborSet_of_triangleFree tri z (allU a ha) (allU b hb) ne
  exact free.mono (show 7 ≤ (A ∪ U).card by rw [card_union_of_disjoint noMeet]; omega)
    _ ⟨unionCl,rfl⟩


#print axioms pivot_below_49
end Sixteen
