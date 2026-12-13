import Regular

/-! Three levels of neighbours among the degree-four vertices.
The restrictions on the columns prevent two paths of length three
from different first neighbours from ending at the same vertex. -/
namespace Sixteen
open Finset SimpleGraph
variable {W I : Type} [Fintype W] [DecidableEq W] [Fintype I] [DecidableEq I]
  {D : SimpleGraph W} [DecidableRel D.Adj] {A : Finset W} {C : W → Finset I}

abbrev friends (D : SimpleGraph W) [DecidableRel D.Adj] (A : Finset W) (v : W) :=
  D.neighborFinset v ∩ A

structure System (D : SimpleGraph W) [DecidableRel D.Adj] (A : Finset W) (C : W → Finset I) : Prop where
  num : Fintype.card I = 7
  col : ∀ x ∈ A, (C x).card = 3
  dis : ∀ x y, D.Adj x y → Disjoint (C x) (C y)
  pair : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → ∀ c, D.Adj a c → D.Adj b c → (C a ∩ C b).card ≤ 2
  triple : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, a ≠ b → a ≠ c → b ≠ c →
    (C a ∩ C b ∩ C c).card ≤ 1
  short : Short D A
  many : ∀ v ∈ A, 2 ≤ (friends D A v).card

theorem step {v x : W} (h : v ∈ friends D A x) : D.Adj x v ∧ v ∈ A :=
  ⟨(D.mem_neighborFinset ..).mp (mem_inter.mp h).1,(mem_inter.mp h).2⟩

theorem two_step (s : System D A C) {x y p : W} (hx : x ∈ A) (hy : y ∈ A)
    (hp : p ∈ A) (xp : D.Adj x p) (yp : D.Adj y p) :
    2 ≤ (C x ∩ C y).card := by
  have h := card_le_univ ((C x ∪ C y) ∪ C p)
  rw [card_union_of_disjoint (disjoint_union_left.mpr
    ⟨s.dis x p xp,s.dis y p yp⟩),s.num,s.col p hp] at h
  have eq := card_union_add_card_inter (C x) (C y)
  rw [s.col x hx,s.col y hy] at eq
  omega

theorem three_step (s : System D A C) {x p q r : W} (hx : x ∈ A) (hp : p ∈ A)
    (hq : q ∈ A) (hr : r ∈ A) (xp : D.Adj x p) (pq : D.Adj p q)
    (qr : D.Adj q r) (xq : x ≠ q) (pr : p ≠ r) :
    r ∉ insert x (D.neighborFinset x) ∧ 2 ≤ (C r \ C x).card ∧ C r \ C x ⊆ C p := by
  have lb := two_step s hx hq hp xp pq.symm
  have t := s.pair x hx q hq xq p xp pq.symm
  have meet := two_step s hr hp hq qr.symm pq
  have sep := s.dis x p xp
  have sub : C r ∩ C p ⊆ C r \ C x := by
    intro z hz
    exact mem_sdiff.mpr ⟨(mem_inter.mp hz).1,fun h => Finset.disjoint_left.mp sep h
      (mem_inter.mp hz).2⟩
  have size := meet.trans (card_le_card sub)
  have full : (C x ∪ C q) ∪ C p = univ := by
    apply eq_univ_of_card
    rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨sep,s.dis q p pq.symm⟩),
      s.col p hp,s.num]
    have eq := card_union_add_card_inter (C x) (C q)
    rw [s.col x hx,s.col q hq] at eq
    omega
  refine ⟨?_,size,?_⟩
  · intro hit
    rcases mem_insert.mp hit with eq|inN
    · simp [eq] at size

    · exact pr (s.short x hx q hq xq p hp xp pq.symm r ((D.mem_neighborFinset ..).mp inN) qr)
  · intro z hz
    have mem : z ∈ (C x ∪ C q) ∪ C p := full.symm ▸ mem_univ z
    rcases mem_union.mp mem with h|h
    · rcases mem_union.mp h with a|a
      · exact False.elim ((mem_sdiff.mp hz).2 a)
      · exact False.elim (Finset.disjoint_left.mp (s.dis q r qr) a (mem_sdiff.mp hz).1)
    · exact h

set_option maxHeartbeats 800000 in
theorem layers (s : System D A C) (x : W) (hx : x ∈ A) :
    1 + (friends D A x).card +
      2 * (∑ p ∈ friends D A x, ((friends D A p).card - 1)) ≤ A.card := by
  let P := friends D A x
  let children (p : W) := (friends D A p).erase x
  let Q := P.biUnion children
  have hp (p : W) (h : p ∈ P) := step h
  have child (p : W) (h : p ∈ P) : (children p).card = (friends D A p).card - 1 :=
    card_erase_of_mem (mem_inter.mpr ⟨(D.mem_neighborFinset ..).mpr (hp p h).1.symm,hx⟩)
  have apart : (P : Set W).PairwiseDisjoint children := by
    intro p h p' h' ne
    apply Finset.disjoint_left.mpr
    intro q hq hq'
    exact ne (s.short x hx q (step (mem_erase.mp hq).2).2 (mem_erase.mp hq).1.symm p
      (hp p h).2 (hp p h).1 (step (mem_erase.mp hq).2).1.symm p'
      (hp p' h').1 (step (mem_erase.mp hq').2).1.symm)
  have count : Q.card = ∑ p ∈ P, ((friends D A p).card - 1) := by
    rw [show Q = P.biUnion children from rfl,card_biUnion apart]
    exact sum_congr rfl child
  have paths (q : W) (h : q ∈ Q) : ∃ p r : W, p ∈ P ∧ q ∈ children p ∧
      r ∈ friends D A q ∧ r ≠ p := by
    obtain ⟨p,hp',hq⟩ := mem_biUnion.mp h
    have cnt := s.many q (step (mem_erase.mp hq).2).2
    obtain ⟨r,hr,ne⟩ := exists_mem_ne (s := friends D A q) (by omega) p
    exact ⟨p,r,hp',hq,hr,ne⟩
  choose! p r hh using paths
  have qh (q : W) (h : q ∈ Q) := step (mem_erase.mp (hh q h).2.1).2
  have rh (q : W) (h : q ∈ Q) := step (hh q h).2.2.1
  have qx (q : W) (h : q ∈ Q) := (mem_erase.mp (hh q h).2.1).1
  have out (q : W) (h : q ∈ Q) :=
    three_step s hx (hp _ (hh q h).1).2 (qh q h).2 (rh q h).2 (hp _ (hh q h).1).1
      (qh q h).1 (rh q h).1 (qx q h).symm (hh q h).2.2.2.symm
  have inj : Set.InjOn r Q := by
    intro q h z k eq
    by_cases same : p q = p z
    · by_contra ne
      have adj : D.Adj z (p q) := by rw [same]; exact (qh z k).1.symm
      have diff : D.Adj z (r q) := by rw [eq]; exact (rh z k).1
      exact (hh q h).2.2.2 (s.short q (qh q h).2 z (qh z k).2 ne (p q)
        (hp _ (hh q h).1).2 (qh q h).1.symm adj (r q) (rh q h).1 diff).symm
    have other : C (r q) \ C x ⊆ C (p z) := by rw [eq]; exact (out z k).2.2
    have small := s.triple (p q) (hp _ (hh q h).1).2 (p z) (hp _ (hh z k).1).2
      (r q) (rh q h).2 same (hh q h).2.2.2.symm (by rw [eq]; exact (hh z k).2.2.2.symm)
    have big := (out q h).2.1.trans (card_le_card (subset_inter
      (subset_inter (out q h).2.2 other) sdiff_subset))
    omega
  have away : Disjoint (insert x P) Q := by
    apply Finset.disjoint_right.mpr
    intro q h hq
    rcases mem_insert.mp hq with eq|hp'
    · exact qx q h eq
    · have a := two_step s hx (qh q h).2 (hp _ (hh q h).1).2 (hp _ (hh q h).1).1 (qh q h).1.symm
      rw [disjoint_iff_inter_eq_empty.mp (s.dis x q (hp q hp').1),card_empty] at a
      omega
  have sep : Disjoint (insert x P ∪ Q) (Q.image r) := by
    apply Finset.disjoint_right.mpr
    intro z hz h
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hz
    rcases mem_union.mp h with hit|hit
    · exact (out q hq).1 (insert_subset_insert x (show P ⊆ D.neighborFinset x from inter_subset_left) hit)
    · have a := two_step s hx (qh _ hit).2 (hp _ (hh _ hit).1).2 (hp _ (hh _ hit).1).1
        (qh _ hit).1.symm
      have e := card_sdiff_add_card_inter (C (r q)) (C x)
      rw [s.col _ (rh q hq).2,inter_comm] at e
      have := (out q hq).2.1
      omega
  have inside : (insert x P ∪ Q) ∪ Q.image r ⊆ A := by
    refine union_subset (union_subset (insert_subset hx inter_subset_right)
      (fun z hz => (qh z hz).2)) ?_
    intro z hz
    obtain ⟨q,h,rfl⟩ := mem_image.mp hz
    exact (rh q h).2
  have total := card_le_card inside
  have nx : x ∉ P := fun h => (hp _ h).1.ne rfl
  rw [card_union_of_disjoint sep,card_image_of_injOn inj,card_union_of_disjoint away,
    card_insert_of_notMem nx,count] at total
  change 1 + P.card + 2 * (∑ p ∈ P, ((friends D A p).card - 1)) ≤ A.card
  omega

#print axioms layers
end Sixteen
