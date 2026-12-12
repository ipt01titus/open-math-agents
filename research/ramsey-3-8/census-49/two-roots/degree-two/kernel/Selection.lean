import Walk

/-! A selected list records distinct row indices. Its values in the pool
may repeat. The two pruning rules follow from the independent-set bound. -/
namespace TwoContacts.Kernel
open Finset RamseyCensus

def Tracks (r : Pool) (T : Rows) (f : L → Nat) :=
  ∀ i, f i < r.size ∧ ∀ v ∈ T i, (row r (f i)).testBit v.val = true

variable {g : Code} {d : Book} {r : Pool} {T : Rows} {f : L → Nat}

theorem count_rule (db : Sound g d) (valid : Valid g d r) (track : Tracks r T f)
    (good : Good g T) (k : Fin d.len) (J : Finset L)
    (h : ∀ i ∈ J, (hits r k.val).testBit (f i) = false) :
    J.card + weight d k.val ≤ 7 := by
  let S := pick (n:=17) (points d k.val)
  have st : S.card = weight d k.val ∧ Stable g S := db k
  rw [← st.1]
  apply good J S st.2
  intro i hi
  apply Finset.disjoint_left.mpr
  intro v hv hs
  have b := hits_mem valid ⟨f i,(track i).1⟩ k v ((track i).2 v hv) (mem_pick.mp hs)
  exact Bool.noConfusion (b.symm.trans (h i hi))

theorem rules (db : Sound g d) (valid : Valid g d r) (track : Tracks r T f)
    (good : Good g T) (k : Fin d.len) (I : List L) (nd : I.Nodup) :
    let m := hits r k.val
    let used := weight d k.val + misses (I.map f) m
    (7 ≤ used → ∀ i ∉ I, m.testBit (f i) = true) ∧
    (I.length < used → ∃ i ∉ I, m.testBit (f i) = true) := by
  intro m used
  let miss := fun i : L => !(m.testBit (f i))
  let J := (I.filter miss).toFinset
  have size : J.card = misses (I.map f) m := by
    rw [misses,List.filter_map,List.length_map]
    exact List.toFinset_card_of_nodup (nd.filter miss)
  have sub (i : L) (hi : i ∈ J) : i ∈ I ∧ m.testBit (f i) = false := by
    simpa [J,miss] using hi
  have hused : used = weight d k.val + J.card := by rw [size]
  constructor
  · intro big i hi
    by_contra! h
    have le := count_rule db valid track good k (insert i J) (by
      intro a ha
      rcases mem_insert.mp ha with rfl | inJ
      · exact Bool.eq_false_iff.mpr h
      · exact (sub a inJ).2)
    rw [card_insert_of_notMem (show i ∉ J from fun hin => hi (sub i hin).1)] at le
    omega
  · intro big
    by_contra! h
    let K := (univ : Finset L) \ I.toFinset
    have sz : K.card = 7 - I.length := by
      rw [card_sdiff_of_subset (subset_univ _),card_univ,List.toFinset_card_of_nodup nd]
      rfl
    have rest (i : L) (hi : i ∈ K) : i ∉ I := by simpa [K] using hi
    have dis : Disjoint J K := Finset.disjoint_left.mpr fun {i} hj hk => rest i hk (sub i hj).1
    have le := count_rule db valid track good k (J ∪ K) (by
      intro a ha
      rcases mem_union.mp ha with hj | hk
      · exact (sub a hj).2
      · exact Bool.eq_false_iff.mpr (h a (rest a hk)))
    rw [card_union_of_disjoint dis] at le
    omega

lemma packed_bit (r : Pool) (p : List Nat) (i : Nat) (hi : i < p.length) (v : X)
    (h : (row r p[i]).testBit v.val = true) :
    (packed r p).testBit (17*i+v.val) = true := by
  induction p generalizing i with
  | nil => simp at hi
  | cons a p ih =>
    rw [packed,Nat.testBit_or,Bool.or_eq_true]
    cases i with
    | zero => left; simpa using h
    | succ i =>
      right
      rw [Nat.testBit_shiftLeft,decide_eq_true (by omega : 17*i.succ+v.val ≥ 17),
        Bool.true_and,show 17*i.succ+v.val-17 = 17*i+v.val by omega]
      exact ih i (by simpa using hi) (by simpa using h)

lemma repacked (track : Tracks r T f) (I : List L) (nd : I.Nodup) (sz : I.length = 7) :
    ∃ e : Equiv.Perm L, RepresentsRows (packed r (I.map f)) (T ∘ e) := by
  let atIdx (i : L) := I.get ⟨i.val,by rw [sz]; exact i.isLt⟩
  have inj : Function.Injective atIdx := by
    intro i j h
    exact Fin.ext (congrArg (fun z : Fin I.length => z.val) (nd.get_inj_iff.mp h))
  let e := Equiv.ofBijective atIdx ⟨inj,Finite.injective_iff_surjective.mp inj⟩
  refine ⟨e,?_⟩
  intro i v hv
  apply packed_bit r (I.map f) i.val (by rw [List.length_map,sz]; exact i.isLt)
  rw [List.getElem_map]
  exact (track (e i)).2 v hv

end TwoContacts.Kernel
