import Profiles
import Mathlib.Data.List.Sublists
import Mathlib.Algebra.BigOperators.Group.List.Lemmas

/-! Completeness of two finite search procedures used by the support census.
A color relabeling at each augmentation step can be chosen arbitrarily.
The pair search enumerates all multiplicity assignments with the prescribed
column sums and individual upper bounds. -/
namespace RamseyRowCertificate
open Finset
abbrev Family := Multiset (Finset C)

def rename (e : Equiv.Perm C) (m : Family) : Family := m.map (fun s => s.map e.toEmbedding)
def orbitStep (pick : Family → Equiv.Perm C) (k : Nat) (old : Finset Family) : Finset Family :=
  (old.product ((univ : Finset C).powersetCard k)).image fun p =>
    let m := p.2 ::ₘ p.1
    rename (pick m) m

lemma rename_trans (e f : Equiv.Perm C) (m : Family) :
    rename f (rename e m) = rename (e.trans f) m := by
  induction m using Multiset.induction_on with
  | empty => rfl
  | cons s m ih =>
    simp only [rename,Multiset.map_cons] at ih ⊢
    rw [ih]
    simp [Finset.map_map]

lemma orbitStep_complete (pick : Family → Equiv.Perm C) (s : Finset C) (m : Family)
    (old : Finset Family) (found : ∃ e : Equiv.Perm C, rename e m ∈ old) :
    ∃ f : Equiv.Perm C, rename f (s ::ₘ m) ∈ orbitStep pick s.card old := by
  obtain ⟨e,he⟩ := found
  let row := s.map e.toEmbedding
  let previous := rename e m
  let f := pick (row ::ₘ previous)
  refine ⟨e.trans f, mem_image.mpr ⟨(previous,row),mem_product.mpr ⟨he,?_⟩,?_⟩⟩
  · exact mem_powersetCard.mpr ⟨subset_univ _,card_map _⟩
  · simpa only [rename,Multiset.map_cons,row,previous,f] using rename_trans e f (s ::ₘ m)

def column (es : List (Finset C)) (h : Finset C → Nat) (c : C) :=
  (es.map (fun e => if c ∈ e then h e else 0)).sum
def consume (d : C → Nat) (s : Finset C) (n : Nat) :=
  fun c => d c - (if c ∈ s then n else 0)

def fill (cap : Finset C → Nat) : List (Finset C) → (C → Nat) → List (List Nat)
  | [],d => if ∀ c, d c = 0 then [[]] else []
  | s::es,d =>
    (List.range (cap s+1)).flatMap fun n =>
      let remaining := consume d s n
      if (∀ c ∈ s, n ≤ d c) ∧ (∀ c, remaining c ≤ column es cap c)
      then (fill cap es remaining).map (n :: ·)
      else []

lemma column_le (es : List (Finset C)) (h cap : Finset C → Nat)
    (lim : ∀ s ∈ es, h s ≤ cap s) (c : C) : column es h c ≤ column es cap c := by
  induction es with
  | nil => simp [column]
  | cons s es ih =>
    have l := ih (fun p hp => lim p (List.mem_cons_of_mem _ hp))
    have top := lim s (List.mem_cons_self ..)
    by_cases hc : c ∈ s <;> simpa [column,hc] using
      (show (if c ∈ s then h s else 0) + column es h c ≤ (if c ∈ s then cap s else 0) + column es cap c
        from Nat.add_le_add (by split <;> omega) l)

lemma fill_complete (cap h : Finset C → Nat) (es : List (Finset C))
    (lim : ∀ p ∈ es, h p ≤ cap p) : es.map h ∈ fill cap es (column es h) := by
  induction es with
  | nil => simp [fill,column]
  | cons p es ih =>
    have tail (q) (hq : q ∈ es) := lim q (List.mem_cons_of_mem _ hq)
    have hcap := lim p (List.mem_cons_self ..)
    have consumed : consume (column (p::es) h) p (h p) = column es h := by
      funext c; simp [consume,column]
    have first (c : C) (hc : c ∈ p) : h p ≤ column (p :: es) h c := by simp [column,hc]
    simp only [List.map_cons,fill,List.mem_flatMap]
    refine ⟨h p,List.mem_range.mpr (by omega),?_⟩
    rw [if_pos ⟨first,fun c => consumed ▸ column_le es h cap tail c⟩,consumed]
    exact List.mem_map.mpr ⟨es.map h,ih tail,rfl⟩

def rowCount (A : Row → Finset C) (p : Finset C) :=
  (univ.filter (fun i => A i = p)).card

lemma pair_histogram_enumerated (A : Row → Finset C) (ha : Admissible A) (es : List (Finset C))
    (allPairs : ∀ p ∈ es, p.card = 2) :
    es.map (rowCount A) ∈ fill (fun _ => 2) es (column es (rowCount A)) := by
  apply fill_complete
  intro p hp
  exact pair_multiplicity A ha p (allPairs p hp)
def grow (pick : Family → Equiv.Perm C) (seed : Finset Family) : List Nat → Finset Family
  | [] => seed
  | n::ns => orbitStep pick n (grow pick seed ns)

lemma grow_complete (pick : Family → Equiv.Perm C) (seed : Finset Family) (initial : Family)
    (base : ∃ e : Equiv.Perm C, rename e initial ∈ seed) (larger : List (Finset C)) :
    ∃ e : Equiv.Perm C, rename e ((larger : Multiset (Finset C)) + initial) ∈ grow pick seed (larger.map Finset.card) := by
  induction larger with
  | nil => simpa [grow] using base
  | cons s ss ih =>
    change ∃ e : Equiv.Perm C, rename e ((s ::ₘ (ss : Family)) + initial) ∈ orbitStep pick s.card (grow pick seed (ss.map Finset.card))
    rw [Multiset.cons_add]
    exact orbitStep_complete pick s ((ss : Family)+initial) _ ih

lemma column_count (A : Row → Finset C) (es : List (Finset C)) (nd : es.Nodup) (c : C) :
    column es (rowCount A) c = ∑ i, (if A i ∈ es ∧ c ∈ A i then 1 else 0 : Nat) := by
  induction es with
  | nil => simp [column]
  | cons p es ih =>
    obtain ⟨absent,rest⟩ := List.nodup_cons.mp nd
    have split : (if c ∈ p then rowCount A p else 0) =
        ∑ i, (if A i = p ∧ c ∈ p then 1 else 0 : Nat) := by
      by_cases hc : c ∈ p <;> simp [rowCount,hc,Finset.sum_boole]
    change (if c ∈ p then rowCount A p else 0) + column es (rowCount A) c = _
    rw [split,ih rest,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases eq : A i = p
    · simp [eq,absent]
    · simp [eq]

lemma pair_column_from_totals (A : Row → Finset C) (es : List (Finset C)) (nd : es.Nodup)
    (listPairs : ∀ p : Finset C, p ∈ es ↔ p.card = 2) (c : C) :
    column es (rowCount A) c = (RamseyPalette.fiber A c).card -
      ((RamseyPalette.fiber A c).filter (fun i => (A i).card ≠ 2)).card := by
  classical
  rw [column_count A es nd]
  simp_rw [listPairs]
  have totals := Finset.card_filter_add_card_filter_not (s := RamseyPalette.fiber A c) (fun i => (A i).card = 2)
  have filter_eq : (∑ i, if (A i).card = 2 ∧ c ∈ A i then 1 else 0 : Nat) =
      ((RamseyPalette.fiber A c).filter (fun i => (A i).card = 2)).card := by
    simp [Finset.sum_boole,RamseyPalette.fiber,Finset.filter_filter,and_comm]
  rw [filter_eq]
  exact Nat.eq_sub_of_add_eq totals

lemma residual_pair_search_complete (A : Row → Finset C) (ha : Admissible A) (es : List (Finset C))
    (nd : es.Nodup) (listPairs : ∀ p : Finset C, p ∈ es ↔ p.card = 2) :
    es.map (rowCount A) ∈ fill (fun _ => 2) es (fun c => (RamseyPalette.fiber A c).card -
      ((RamseyPalette.fiber A c).filter (fun i => (A i).card ≠ 2)).card) := by
  have eq := funext (pair_column_from_totals A es nd listPairs)
  rw [←eq]
  exact pair_histogram_enumerated A ha es (fun p hp => (listPairs p).mp hp)

/-- The numerically larger side of each complementary pair of support types may
be selected on a four-color palette. Any selection taking at most one side
provides this bound, regardless of ties. -/
lemma four_palette_selection (A : Row → Finset C) (ha : Admissible A) (u : Finset C) (hu : u.card = 4)
    (chosen : Finset (Finset C)) (one_side : ∀ p ∈ chosen, u \ p ∉ chosen) :
    (univ.filter (fun i => A i ⊆ u ∧ ((A i).card ≠ 2 ∨ A i ∈ chosen))).card ≤ 4 := by
  let t := univ.filter (fun i => A i ⊆ u ∧ ((A i).card ≠ 2 ∨ A i ∈ chosen))
  have sub : t.biUnion A ⊆ u := by
    intro c h; obtain ⟨i,hi,mem⟩ := mem_biUnion.mp h
    exact (mem_filter.mp hi).2.1 mem
  have stable : ∀ i ∈ t, ∀ j ∈ t, i ≠ j → ¬ Disjoint (A i) (A j) := by
    intro i hi j hj _ sep
    obtain ⟨iu,memi⟩ := (mem_filter.mp hi).2
    obtain ⟨ju,memj⟩ := (mem_filter.mp hj).2
    have ub := card_le_card (union_subset iu ju)
    rw [card_union_of_disjoint sep] at ub
    have := ha.1 i; have := ha.1 j
    have ci : (A i).card = 2 := by omega
    have cj : (A j).card = 2 := by omega
    have eq : A j = u \ A i := by
      apply eq_of_subset_of_card_le
      · intro c hc
        exact mem_sdiff.mpr ⟨ju hc,fun k => disjoint_left.mp sep k hc⟩
      · rw [card_sdiff_of_subset iu,hu,ci,cj]
    exact (one_side _ (memi.resolve_left (by simp [ci]))) (eq ▸ (memj.resolve_left (by simp [cj])))
  exact (ha.2.2.2.2.1 t stable).trans ((card_le_card sub).trans hu.le)

end RamseyRowCertificate
