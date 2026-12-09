import Mathlib

/-!
Semantic lemmas for the succinct prefix experiment accompanying
PNPSuccinctPrefix.md. The program for an encoded circuit and its bit-cost
analysis are described separately in the note.
-/

namespace SuccinctPrefix

/-- Only the row for the chosen witness records failed circuit evaluations. -/
def mark {U V : Type*} [DecidableEq U] (φ : U → V → Bool) (w row : U) (v : V) : Bool :=
  if row = w then !(φ w v) else false

/-- A candidate can generate the all-zero matrix iff a universally good row exists. -/
theorem silentPivot {U V : Type*} [DecidableEq U] (φ : U → V → Bool) :
    (∃ w, ∀ row v, mark φ w row v = false) ↔ ∃ w, ∀ v, φ w v = true := by
  constructor
  · rintro ⟨w, hw⟩
    exact ⟨w, fun v => by simpa [mark] using hw w v⟩
  · rintro ⟨w, hw⟩
    exact ⟨w, fun row v => by simp [mark, hw]⟩

abbrev Flags := Bool × Bool

/-- A pair of bits encodes the received bit and the expected bit in the active row. -/
def cell (st sample : Flags) : Flags :=
  (st.1 && !sample.1, st.2 && (sample.1 == sample.2))

theorem scanCells (samples : List Flags) (st : Flags) :
    samples.foldl cell st =
      (st.1 && samples.all (fun p => !p.1),
       st.2 && samples.all (fun p => p.1 == p.2)) := by
  induction samples generalizing st with
  | nil => simp
  | cons a rest ih =>
    rw [List.foldl_cons, ih]
    simp [cell, Bool.and_assoc]

/-- Alternatives after a row: everything zero, or exactly one row selected. -/
def rowStep (st row : Flags) : Flags :=
  (st.1 && row.1, (st.2 && row.1) || (st.1 && row.2))

def selectOne : List Flags → Bool
  | [] => false
  | r :: rs => (r.2 && rs.all Prod.fst) || (r.1 && selectOne rs)

theorem scanRows (rows : List Flags) (st : Flags) :
    rows.foldl rowStep st =
      (st.1 && rows.all Prod.fst,
       (st.2 && rows.all Prod.fst) || (st.1 && selectOne rows)) := by
  induction rows generalizing st with
  | nil => simp [selectOne]
  | cons a rest ih =>
    rw [List.foldl_cons, ih]
    simp only [rowStep, List.all_cons, selectOne]
    rcases st with ⟨z, c⟩
    rcases a with ⟨ze, ex⟩
    cases z <;> cases c <;> cases ze <;> cases ex <;>
      cases rest.all Prod.fst <;> cases selectOne rest <;> rfl

/-- The selected row may itself be all zero. All other rows must be zero. -/
theorem selectOne_iff (rows : List Flags) :
    selectOne rows = true ↔ ∃ l r t, rows = l ++ r :: t ∧
      l.all Prod.fst = true ∧ r.2 = true ∧ t.all Prod.fst = true := by
  induction rows with
  | nil =>
    simp [selectOne]
  | cons a rs ih =>
    simp only [selectOne, Bool.or_eq_true, Bool.and_eq_true, ih]
    constructor
    · rintro (⟨he, ht⟩ | ⟨hz, l, r, t, hl, hzl, he, ht⟩)
      · exact ⟨[], a, rs, rfl, rfl, he, ht⟩
      · exact ⟨a :: l, r, t, by simp [hl], by simp [hz, hzl], he, ht⟩
    · rintro ⟨l, r, t, h, hzl, he, ht⟩
      cases l with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact Or.inl ⟨he, ht⟩
      | cons x xs =>
        simp only [List.cons_append, List.cons.injEq] at h
        obtain ⟨rfl, htail⟩ := h
        simp only [List.all_cons, Bool.and_eq_true] at hzl
        exact Or.inr ⟨hzl.1, xs, r, t, htail, hzl.2, he, ht⟩

/-- Starting with the empty matrix, the two flags characterize both tag choices. -/
theorem initialized (rows : List Flags) :
    rows.foldl rowStep (true, false) = (rows.all Prod.fst, selectOne rows) := by
  simp [scanRows]

/-- The extra one following the word records its length, even when it ends in zeros. -/
def markedBit (w : List Bool) (i : ℕ) : Bool :=
  if i = w.length then true else w[i]?.getD false

theorem markedInjective (a b : List Bool) (L : ℕ) (ha : a.length < L) (hb : b.length < L)
    (he : ∀ i < L, markedBit a i = markedBit b i) : a = b := by
  have bound (x y : List Bool) (hx : x.length < L)
      (hm : ∀ i < L, markedBit x i = markedBit y i) : x.length ≤ y.length := by
    by_contra! h
    have hh := hm x.length hx
    simp [markedBit, Nat.ne_of_gt h, List.getElem?_eq_none (Nat.le_of_lt h)] at hh
  have len := Nat.le_antisymm (bound a b ha he) (bound b a hb (fun i hi => (he i hi).symm))
  apply List.ext_getElem len
  intro i hi hj
  have hh := he i (lt_trans hi ha)
  simpa [markedBit, Nat.ne_of_lt hi, Nat.ne_of_lt hj, hi, hj] using hh

#print axioms markedInjective

/-- At the midpoint of the repeated marked-word table, every code and the dead
prefix must leave a different state. The suffix for code c tests its state. -/
theorem midpointInjection {C S : Type*} (state : Option C → S) (finish : S → C → Bool)
    (live : ∀ a b, finish (state (some a)) b = true ↔ a = b)
    (dead : ∀ b, finish (state none) b = false) : Function.Injective state := by
  intro x y heq
  cases x with
  | none =>
    cases y with
    | none => rfl
    | some b =>
      have h := (live b b).2 rfl
      rw [← heq, dead] at h
      contradiction
  | some a =>
    have h := (live a a).2 rfl
    rw [heq] at h
    cases y with
    | none =>
      rw [dead] at h
      contradiction
    | some b => exact congrArg some ((live b a).1 h).symm

/-- Adding the dead state to the count of words of length <= b gives this power of two. -/
theorem layersize (b : ℕ) : (∑ i ∈ Finset.range (b+1), 2^i) + 1 = 2^(b+1) := by
  induction b with
  | zero => decide
  | succ b ih =>
    rw [Finset.sum_range_succ, Nat.add_right_comm, ih, pow_succ]
    omega

#print axioms midpointInjection
#print axioms layersize
#print axioms silentPivot
#print axioms scanCells
#print axioms scanRows
#print axioms selectOne_iff
#print axioms initialized

end SuccinctPrefix
