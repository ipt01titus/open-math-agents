import Std

/-! Private witnesses for a fixed labelled grid. The predicate `Valid` can
be any set of allowed completions, in particular the standard Sudoku rules. -/
namespace SudokuPrivateClues

abbrev Cell := Fin 9 × Fin 9
abbrev Grid := Cell → Fin 9
abbrev Mask := Cell → Prop

def Agrees (p : Mask) (g h : Grid) := ∀ i, p i → h i = g i
def Proper (valid : Grid → Prop) (g : Grid) (p : Mask) :=
  ∀ h, valid h → Agrees p g h → h = g
def Erase (p : Mask) (x : Cell) : Mask := fun i => p i ∧ i ≠ x
def Minimal (valid : Grid → Prop) (g : Grid) (p : Mask) :=
  Proper valid g p ∧ ∀ x, p x → ¬ Proper valid g (Erase p x)

theorem erasedWitness {valid g p} (hm : Minimal valid g p) {x} (hx : p x) :
    ∃ h, valid h ∧ Agrees (Erase p x) g h ∧ h x ≠ g x := by
  classical
  apply Classical.byContradiction
  intro hn
  apply hm.2 x hx
  intro h vh ah
  apply hm.1 h vh
  intro j hj
  by_cases eq : j = x
  · subst j
    apply Classical.byContradiction
    intro changed
    exact hn ⟨h, vh, ah, changed⟩
  · exact ah j ⟨hj, eq⟩

/-- A witnessed clue in a larger endpoint belongs to every proper submask. -/
theorem privateClueRequired {valid g p q x h}
    (sub : ∀ i, q i → p i) (proper : Proper valid g q) (allowed : valid h)
    (agrees : Agrees (Erase p x) g h) (changed : h x ≠ g x) : q x := by
  classical
  apply Classical.byContradiction
  intro absent
  have eq := proper h allowed (fun i hi => agrees i ⟨sub i hi, fun e => absent (e ▸ hi)⟩)
  exact changed (congrFun eq x)

/-- If several clues are erased together, distinct erased clues supply
distinct alternative completions of the remaining puzzle. -/
theorem distinctWitnesses {g : Grid} {p : Mask} {x y : Cell} {h k : Grid}
    (distinct : x ≠ y) (hx : p x) (hx' : h x ≠ g x)
    (ky : Agrees (Erase p y) g k) : h ≠ k := by
  intro eq
  subst k
  exact hx' (ky x ⟨hx, distinct⟩)

def SameBox (x y : Cell) : Prop :=
  x.1.val / 3 = y.1.val / 3 ∧ x.2.val / 3 = y.2.val / 3

/-- Every solution of a standard Sudoku contains each digit in every box. -/
def BoxComplete (h : Grid) := ∀ x : Cell, ∀ d : Fin 9, ∃ y, SameBox x y ∧ h y = d

/-- The two row/column tests may be checked in distinct relaxations containing
all valid solutions after erasure, so both implications apply to the witness. -/
theorem incompatibleForcedAxes {valid g p} (hm : Minimal valid g p)
    (boxes : ∀ h, valid h → BoxComplete h) {x} (hx : p x)
    (row : ∀ h, valid h → Agrees (Erase p x) g h →
      ∀ y, SameBox x y → h y = g x → y.1 = x.1)
    (col : ∀ h, valid h → Agrees (Erase p x) g h →
      ∀ y, SameBox x y → h y = g x → y.2 = x.2) : False := by
  obtain ⟨h, vh, ah, changed⟩ := erasedWitness hm hx
  obtain ⟨y, inBox, value⟩ := boxes h vh x (g x)
  have eq : y = x := Prod.ext (row h vh ah y inBox value) (col h vh ah y inBox value)
  exact changed (eq ▸ value)


/-- For each removed clue there is a separate completion, besides the original
grid. The map is injective even when the allowed family of grids is arbitrary. -/
theorem witnessesAfterBatchErasure {valid g p} (vg : valid g) (hm : Minimal valid g p)
    (removed : Mask) :
    ∃ f : Option {x // p x ∧ removed x} → Grid,
      (∀ a b, f a = f b → a = b) ∧
      (∀ a, valid (f a) ∧ Agrees (fun j => p j ∧ ¬ removed j) g (f a)) := by
  classical
  let w (a : {x // p x ∧ removed x}) := Classical.choose (erasedWitness hm a.property.1)
  have spec (a : {x // p x ∧ removed x}) :
      valid (w a) ∧ Agrees (Erase p a.val) g (w a) ∧ w a a.val ≠ g a.val :=
    Classical.choose_spec (erasedWitness hm a.property.1)
  let f : Option {x // p x ∧ removed x} → Grid := fun a => a.elim g w
  refine ⟨f, ?_, ?_⟩
  · intro a b eq
    cases a with
    | none =>
      cases b with
      | none => rfl
      | some b => exact False.elim ((spec b).2.2 (congrFun eq.symm b.val))
    | some a =>
      cases b with
      | none => exact False.elim ((spec a).2.2 (congrFun eq a.val))
      | some b =>
        apply congrArg some
        apply Subtype.ext
        apply Classical.byContradiction
        intro ne
        exact distinctWitnesses ne a.property.1 (spec a).2.2 (spec b).2.1 eq
  · intro a
    cases a with
    | none => exact ⟨vg, fun _ _ => rfl⟩
    | some a =>
      refine ⟨(spec a).1, ?_⟩
      intro j hj
      exact (spec a).2.1 j ⟨hj.1, fun eq => hj.2 (eq ▸ a.property.2)⟩

noncomputable def axisScore (turn straight : Prop) : Nat := by
  classical
  exact if straight then 0 else if turn then 1 else 2

theorem score_le_two (p q : Prop) : axisScore p q ≤ 2 := by
  classical
  unfold axisScore
  split <;> (try split) <;> decide

theorem score_le_one {p q : Prop} (hp : p) : axisScore p q ≤ 1 := by
  classical
  by_cases h : q <;> simp [axisScore, h, hp]

/-- R and C are sets of destinations allowed after erasing x in independent
relaxations. A single genuine alternative destination belongs to both. -/
theorem sharedDestinationScore (x y : Cell) (R C : Cell → Prop)
    (ne : y ≠ x) (ry : R y) (cy : C y) :
    axisScore (∃ z, R z ∧ z.1 ≠ x.1) (∃ z, R z ∧ z.1 ≠ x.1 ∧ z.2 = x.2)
    + axisScore (∃ z, C z ∧ z.2 ≠ x.2) (∃ z, C z ∧ z.2 ≠ x.2 ∧ z.1 = x.1) ≤ 2 := by
  classical
  by_cases r : y.1 = x.1
  · have c : y.2 ≠ x.2 := fun e => ne (Prod.ext r e)
    have h : ∃ z, C z ∧ z.2 ≠ x.2 ∧ z.1 = x.1 := ⟨y, cy, c, r⟩
    simpa only [axisScore, if_pos h, Nat.add_zero] using
      (score_le_two (∃ z, R z ∧ z.1 ≠ x.1) (∃ z, R z ∧ z.1 ≠ x.1 ∧ z.2 = x.2))
  · by_cases c : y.2 = x.2
    · have h : ∃ z, R z ∧ z.1 ≠ x.1 ∧ z.2 = x.2 := ⟨y, ry, r, c⟩
      simpa only [axisScore, if_pos h, Nat.zero_add] using
        (score_le_two (∃ z, C z ∧ z.2 ≠ x.2) (∃ z, C z ∧ z.2 ≠ x.2 ∧ z.1 = x.1))
    · apply Nat.add_le_add (score_le_one (q := _) ⟨y, ry, r⟩) (score_le_one (q := _) ⟨y, cy, c⟩)

end SudokuPrivateClues

#print axioms SudokuPrivateClues.privateClueRequired
#print axioms SudokuPrivateClues.incompatibleForcedAxes
#print axioms SudokuPrivateClues.witnessesAfterBatchErasure
#print axioms SudokuPrivateClues.sharedDestinationScore
