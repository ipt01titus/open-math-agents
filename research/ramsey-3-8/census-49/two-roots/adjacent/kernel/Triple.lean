import FourShared

/-! A local obstruction based on three common neighbours. -/
namespace NextRoot
open SimpleGraph Finset
variable {W : Type} [Fintype W] [DecidableEq W] {G : SimpleGraph W} [DecidableRel G.Adj]


def Close (G : SimpleGraph W) [DecidableRel G.Adj] : Prop :=
  ∀ p q, p ≠ q → (priv G p q).card = 3 →
    ∃ a ∈ priv G p q, ∃ b ∈ priv G q p,
      ¬G.Adj a b ∧ ∀ i ∈ priv G p q, ∀ j ∈ priv G q p, ¬G.Adj i j → i = a ∧ j = b

omit [DecidableEq W] in
lemma stable (ht : G.CliqueFree 3) (x : W) {a b : W}
    (ha : a ∈ G.neighborFinset x) (hb : b ∈ G.neighborFinset x) : ¬G.Adj a b :=
  fun e => G.isIndepSet_neighborSet_of_triangleFree ht x ((G.mem_neighborFinset ..).mp ha)
    ((G.mem_neighborFinset ..).mp hb) e.ne e

omit [Fintype W] [DecidableRel G.Adj] in
lemma combine {A B : Finset W} (s : Gᶜ.IsClique A) (t : Gᶜ.IsClique B)
    (h : ∀ a ∈ A, ∀ b ∈ B, ¬G.Adj a b) : Gᶜ.IsClique (↑(A ∪ B) : Set W) := by
  intro a ha b hb ne
  rcases mem_union.mp ha with l|l <;> rcases mem_union.mp hb with r|r
  · exact s l r ne
  · exact ⟨ne,h a l b r⟩
  · exact ⟨ne,fun e => h b r a l e.symm⟩
  · exact t l r ne

variable {L : Finset W} {p q r : W}

lemma limit (ht : G.CliqueFree 3) (hi : Gᶜ.CliqueFree 8)
    (sz : L.card = 3) (lp : L ⊆ G.neighborFinset p) (lq : L ⊆ G.neighborFinset q)
    {A B : Finset W} (a : A ⊆ G.neighborFinset p \ L)
    (b : B ⊆ G.neighborFinset q \ L)
    (dis : Disjoint A B) (none : ∀ i ∈ A, ∀ j ∈ B, ¬G.Adj i j) :
    A.card + B.card ≤ 4 := by
  have il : Gᶜ.IsClique L := fun _ h _ k ne => ⟨ne, stable ht p (lp h) (lp k)⟩
  have ia : Gᶜ.IsClique A := fun _ h _ k ne =>
    ⟨ne,stable ht p (mem_sdiff.mp (a h)).1 (mem_sdiff.mp (a k)).1⟩
  have ib : Gᶜ.IsClique B := fun _ h _ k ne =>
    ⟨ne,stable ht q (mem_sdiff.mp (b h)).1 (mem_sdiff.mp (b k)).1⟩
  have apart : Disjoint (A ∪ B) L := by
    apply Finset.disjoint_left.mpr
    intro z hz h
    rcases mem_union.mp hz with h'|h'
    · exact (mem_sdiff.mp (a h')).2 h
    · exact (mem_sdiff.mp (b h')).2 h
  have all := combine (combine ia ib none) il (by
    intro z hz i h
    rcases mem_union.mp hz with h'|h'
    · exact stable ht p (mem_sdiff.mp (a h')).1 (lp h)
    · exact stable ht q (mem_sdiff.mp (b h')).1 (lq h))
  by_contra! big
  apply hi.mono (show 8 ≤ ((A ∪ B) ∪ L).card by
    rw [card_union_of_disjoint apart,card_union_of_disjoint dis,sz]; omega) _
  exact ⟨all,rfl⟩

lemma pair_size (reg : ∀ a, G.degree a = 7)
    (cap : ∀ x y, x ≠ y → (G.neighborFinset x ∩ G.neighborFinset y).card ≤ 4)
    (ne : p ≠ q) (sz : L.card = 3)
    (lp : L ⊆ G.neighborFinset p) (lq : L ⊆ G.neighborFinset q)
    {t : W} (hp : t ∈ G.neighborFinset p \ L) (hq : t ∈ G.neighborFinset q \ L) :
    (priv G p q).card = 3 ∧ G.neighborFinset p ∩ G.neighborFinset q = insert t L := by
  have s : (insert t L).card = 4 := by rw [card_insert_of_notMem (mem_sdiff.mp hp).2,sz]
  have e : insert t L = G.neighborFinset p ∩ G.neighborFinset q :=
    eq_of_subset_of_card_le (insert_subset (mem_inter.mpr ⟨(mem_sdiff.mp hp).1,
      (mem_sdiff.mp hq).1⟩) (subset_inter lp lq)) ((cap p q ne).trans s.ge)
  have f := card_sdiff_add_card_inter (G.neighborFinset p) (G.neighborFinset q)
  rw [← e,s,card_neighborFinset_eq_degree,reg] at f
  exact ⟨by unfold priv; omega,e.symm⟩

lemma side (lp : L ⊆ G.neighborFinset q) :
    priv G p q ⊆ G.neighborFinset p \ L :=
  fun _ h => mem_sdiff.mpr ⟨(mem_sdiff.mp h).1,fun k => (mem_sdiff.mp h).2 (lp k)⟩

end NextRoot
