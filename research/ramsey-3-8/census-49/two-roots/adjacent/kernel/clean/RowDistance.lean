import Distance

/-! Reassemble as in RootCount.assemble to apply the two-neighbour bound
to row pairs and to a row paired with a vertex in the core. -/
open Finset SimpleGraph RamseyNumbers
namespace CleanRoot
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]

def Spaced (M : I → Finset V) : Prop :=
  ∀ i j, i ≠ j → 3 ≤ (M i \ M j).card ∧ 8 ≤ (M i ∪ M j).card

def Eligible (D : SimpleGraph V) [DecidableRel D.Adj] (R : Finset V) : Prop :=
  ∀ x, x ∉ R → 2 ≤ (R \ D.neighborFinset x).card

set_option maxHeartbeats 2200000 in
theorem spacing
    (D : SimpleGraph V) [DecidableRel D.Adj] (M : I → Finset V)
    (n : Fintype.card V = 20) (num : Fintype.card I = 7) (tri : D.CliqueFree 3)
    (free : Dᶜ.CliqueFree 7) (stable : ∀ i, Dᶜ.IsClique (M i))
    (limit : ∀ (J : Finset I) (S : Finset V), Dᶜ.IsClique S →
      (∀ a ∈ J, Disjoint (M a) S) → J.card + S.card ≤ 7) :
    Spaced M ∧ ∀ i, Eligible D (M i) := by
  classical
  let C (x : V) := univ.filter (fun i => x ∈ M i)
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
  have leftN (x : V) :
      G.neighborFinset (a x) = (D.neighborFinset x).map a ∪ (C x).map b := by
    ext z
    rcases z with (t|i)|u <;> simp [G,F,R,av,bv,C]
  have rightN (i : I) : G.neighborFinset (b i) = insert v ((M i).map a) := by
    ext z
    rcases z with (x|j)|u <;> simp [G,F,R,av,bv,v]
  have dright (i : I) : G.degree (b i) = (M i).card + 1 := by
    rw [← card_neighborFinset_eq_degree,rightN,card_insert_of_notMem (by simp [v,av]),card_map]
  constructor
  · intro i j ne
    have pair : Gᶜ.Adj (b j) (b i) := ⟨b.injective.ne ne.symm,id⟩
    have h := separate_neighbors ord ht hi (b j) (b i) pair
    have e : G.neighborFinset (b i) \ G.neighborFinset (b j) = (M i \ M j).map a := by
      rw [rightN,rightN]
      ext z
      rcases z with (t|k)|u <;> simp [av,v]
    rw [e,card_map,dright] at h
    have q := card_sdiff_add_card (M i) (M j)
    exact ⟨h.1,by omega⟩
  intro i x miss
  have pair : Gᶜ.Adj (a x) (b i) := ⟨by simp [av,bv],miss⟩
  have h := (separate_neighbors ord ht hi (a x) (b i) pair).1
  have e : G.neighborFinset (b i) \ G.neighborFinset (a x) =
      insert v ((M i \ D.neighborFinset x).map a) := by
    rw [rightN,leftN]
    ext z
    rcases z with (t|k)|u <;> simp [av,bv,v]
  rw [e,card_insert_of_notMem (by simp [v,av]),card_map] at h
  omega

#print axioms spacing
end CleanRoot
