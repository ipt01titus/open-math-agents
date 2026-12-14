import FourShared

/-! Reconstruct the regular graph directly from a core and its rows. -/
open Finset SimpleGraph RamseyNumbers
open OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2
namespace NextRoot

set_option maxHeartbeats 1800000 in
theorem realize
    {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
    (D : SimpleGraph V) [DecidableRel D.Adj] (y : V) (M : I → Finset V)
    (n : Fintype.card V = 20) (num : Fintype.card I = 7) (tri : D.CliqueFree 3)
    (free : Dᶜ.CliqueFree 7) (dy : D.degree y = 3)
    (rows : ∀ i, (M i).card = 6) (stable : ∀ i, Dᶜ.IsClique (M i))
    (col : ∀ x, (univ.filter fun i => x ∈ M i).card + D.degree x = 7)
    (limit : ∀ (J : Finset I) (S : Finset V), Dᶜ.IsClique S →
      (∀ a ∈ J, Disjoint (M a) S) → J.card + S.card ≤ 7)
    (stop : ∀ (W : Type) [Fintype W] [DecidableEq W] (G : SimpleGraph W) [DecidableRel G.Adj],
      Fintype.card W = 28 → G.CliqueFree 3 → Gᶜ.CliqueFree 8 → (∀ z, G.degree z = 7) →
      ∀ v w, Gᶜ.Adj v w → (priv G v w).card = 3 → (priv G w v).card = 3 →
        ((∀ x ∈ D.neighborFinset y, ∀ i ∉ (univ.filter fun j => y ∈ M j), x ∈ M i) →
          ∀ i ∈ priv G v w, ∀ x ∈ priv G w v, G.Adj i x) → False) : False := by
  classical
  let C (x : V) := univ.filter (fun i => x ∈ M i)
  let Y := univ \ C y
  have cy : (C y).card = 4 := by
    have : (C y).card + D.degree y = 7 := col y
    omega
  have sy : Y.card = 3 := by
    unfold Y
    rw [card_sdiff_of_subset (subset_univ _),card_univ,num,cy]
  let F : SimpleGraph (V ⊕ I) := {
    Adj := fun a b => match a,b with
      | .inl i, .inl j => D.Adj i j
      | .inl i, .inr u => i ∈ M u
      | .inr u, .inl i => i ∈ M u
      | .inr _, .inr _ => False
    symm := by
      constructor
      intro a b
      cases a <;> cases b <;> first | exact fun h => h | exact fun h => SimpleGraph.Adj.symm h
    loopless := by
      constructor
      intro a
      cases a with
      | inl i => exact D.loopless.irrefl i
      | inr _ => exact id
  }
  have tf : F.CliqueFree 3 := by
    intro W h
    obtain ⟨a,b,c,ab,ac,bc,_⟩ := SimpleGraph.is3Clique_iff.mp h
    have cross (i j : V) (u : I) (e : D.Adj i j) (p : i ∈ M u) (q : j ∈ M u) :=
      (stable u p q e.ne).2 e
    cases a <;> cases b <;> cases c
    · exact tri _ (SimpleGraph.is3Clique_triple_iff.mpr ⟨ab,ac,bc⟩)
    · exact cross _ _ _ ab ac bc
    · exact cross _ _ _ ac ab bc
    · exact bc
    · exact cross _ _ _ bc ab ac
    · exact ac
    · exact ab
    · exact ab
  let R : V ⊕ I → Prop := Sum.elim (fun _ => False) (fun _ => True)
  let G : SimpleGraph ((V ⊕ I) ⊕ Unit) := {
    Adj := fun a b => match a,b with
      | .inl i, .inl j => F.Adj i j
      | .inl i, .inr _ => R i
      | .inr _, .inl i => R i
      | .inr _, .inr _ => False
    symm := by
      constructor
      intro a b
      cases a <;> cases b <;> first | exact fun h => h | exact fun h => SimpleGraph.Adj.symm h
    loopless := by
      constructor
      intro a
      cases a with
      | inl i => exact F.loopless.irrefl i
      | inr _ => exact id
  }
  let v : (V ⊕ I) ⊕ Unit := Sum.inr ()
  let a : V ↪ ((V ⊕ I) ⊕ Unit) :=
    ⟨fun x => Sum.inl (Sum.inl x),fun _ _ h => Sum.inl.inj (Sum.inl.inj h)⟩
  let b : I ↪ ((V ⊕ I) ⊕ Unit) :=
    ⟨fun i => Sum.inl (Sum.inr i),fun _ _ h => Sum.inr.inj (Sum.inl.inj h)⟩
  have av (x : V) : a x = Sum.inl (Sum.inl x) := rfl
  have bv (i : I) : b i = Sum.inl (Sum.inr i) := rfl
  have ord : Fintype.card ((V ⊕ I) ⊕ Unit) = 28 := by simp [n,num]
  have ht : G.CliqueFree 3 := by
    intro W h
    obtain ⟨x,z,t,xz,xt,zt,_⟩ := SimpleGraph.is3Clique_iff.mp h
    have cross (i j : V ⊕ I) (e : F.Adj i j) (p : R i) (q : R j) : False := by
      cases i <;> cases j <;> first | exact p | exact q | exact e
    cases x <;> cases z <;> cases t
    · exact tf _ (SimpleGraph.is3Clique_triple_iff.mpr ⟨xz,xt,zt⟩)
    · exact cross _ _ xz xt zt
    · exact cross _ _ xt xz zt
    · exact zt
    · exact cross _ _ zt xz xt
    · exact xt
    · exact xz
    · exact xz
  have hi : Gᶜ.CliqueFree 8 := by
    intro E h
    let S := E.toLeft.toLeft
    let J := E.toLeft.toRight
    have e : E.toLeft.card + E.toRight.card = 8 := card_toLeft_add_card_toRight.trans h.2
    have e' : S.card + J.card = E.toLeft.card := card_toLeft_add_card_toRight
    have left (x : V) (hx : x ∈ S) : a x ∈ E := mem_toLeft.mp (mem_toLeft.mp hx)
    have right (i : I) (hi : i ∈ J) : b i ∈ E := mem_toLeft.mp (mem_toRight.mp hi)
    have is : Dᶜ.IsClique S := fun {x} hx {z} hz ne =>
      ⟨ne,(h.1 (left x hx) (left z hz) (a.injective.ne ne)).2⟩
    have miss (i : I) (ih : i ∈ J) : Disjoint (M i) S := by
      apply Finset.disjoint_left.mpr
      intro x hi' hx
      have ne : a x ≠ b i := by simp [av,bv]
      exact (h.1 (left x hx) (right i ih) ne).2 hi'
    have cap := limit J S is miss
    have pos : 0 < E.toRight.card := by omega
    obtain ⟨u,hu⟩ := card_pos.mp pos
    have zero : J.card = 0 := by
      by_contra! bad
      obtain ⟨i,ih⟩ := card_pos.mp (Nat.pos_of_ne_zero bad)
      exact (h.1 (right i ih) (mem_toRight.mp hu) (by simp [bv])).2 trivial
    have le := card_le_univ E.toRight
    rw [Fintype.card_unit] at le
    exact free.mono (show 7 ≤ S.card by omega) _ ⟨is,rfl⟩
  have root : G.neighborFinset v = univ.map b := by
    ext z
    rcases z with (x|i)|u <;> simp [G,F,R,v,bv]
  have leftN (x : V) :
      G.neighborFinset (a x) = (D.neighborFinset x).map a ∪ (C x).map b := by
    ext z
    rcases z with (t|i)|u <;> simp [G,F,R,av,bv,C]
  have rightN (i : I) : G.neighborFinset (b i) = insert v ((M i).map a) := by
    ext z
    rcases z with (x|j)|u <;> simp [G,F,R,av,bv,v]
  have reg (z : (V ⊕ I) ⊕ Unit) : G.degree z = 7 := by
    rw [← card_neighborFinset_eq_degree]
    rcases z with (x|i)|u
    · have d : Disjoint ((D.neighborFinset x).map a) ((C x).map b) := by
        apply Finset.disjoint_left.mpr
        intro z hz hz'
        obtain ⟨i',_,rfl⟩ := mem_map.mp hz
        obtain ⟨j,_,eq⟩ := mem_map.mp hz'
        simp [av,bv] at eq
      change (G.neighborFinset (a x)).card = 7
      rw [leftN,card_union_of_disjoint d,card_map,card_map,card_neighborFinset_eq_degree,add_comm]
      exact col x
    · change (G.neighborFinset (b i)).card = 7
      rw [rightN,card_insert_of_notMem (by simp [v,av]),card_map,rows]
    · change (G.neighborFinset v).card = 7
      rw [root,card_map,card_univ,num]
  have pair : Gᶜ.Adj v (a y) := ⟨by simp [v,av],fun h => h⟩
  have pe : priv G (a y) v = (D.neighborFinset y).map a := by
    unfold priv
    rw [leftN,root]
    ext z
    rcases z with (x|i)|u <;> simp [av,bv]
  have qe : priv G v (a y) = Y.map b := by
    unfold priv
    rw [leftN,root]
    ext z
    rcases z with (x|i)|u <;> simp [av,bv,Y]
  apply stop _ G ord ht hi reg v (a y) pair
  · rw [qe,card_map,sy]
  · rw [pe,card_map,card_neighborFinset_eq_degree,dy]
  intro all t ht' z hz
  rw [pe] at hz
  rw [qe] at ht'
  obtain ⟨x,hx,rfl⟩ := mem_map.mp hz
  obtain ⟨i,ih,rfl⟩ := mem_map.mp ht'
  exact all x hx i (mem_sdiff.mp ih).2

#print axioms realize
end NextRoot
