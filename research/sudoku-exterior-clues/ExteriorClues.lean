import PrivateClues

namespace SudokuExteriorClues
open SudokuPrivateClues

def BoxInjective (g : Grid) : Prop :=
  ∀ x y, SameBox x y → g x = g y → x = y

/-- After erasure, the incoming digit has a blank native position in the same box.
Both regional relaxations must admit that very same position. -/
theorem sharedIncoming {valid g p} (vg : BoxComplete g)
    (inj : ∀ h, valid h → BoxInjective h) (hm : Minimal valid g p)
    {x} (hx : p x) (H V : Cell → Prop)
    (hH : ∀ h, valid h → Agrees (Erase p x) g h →
      ∀ y, SameBox x y → h x = g y → H y)
    (hV : ∀ h, valid h → Agrees (Erase p x) g h →
      ∀ y, SameBox x y → h x = g y → V y) :
    ∃ y, SameBox x y ∧ ¬ p y ∧ H y ∧ V y := by
  obtain ⟨h, vh, ah, changed⟩ := erasedWitness hm hx
  obtain ⟨y, box, value⟩ := vg x (h x)
  have ne : y ≠ x := fun e => changed (e ▸ value.symm)
  have blank : ¬ p y := by
    intro hy
    have eq := ah y ⟨hy, ne⟩
    exact ne (inj h vh x y box (value.symm.trans eq.symm)).symm
  exact ⟨y, box, blank, hH h vh ah y box value.symm, hV h vh ah y box value.symm⟩

/-- A retained external clue in the same column can block an incoming digit. -/
theorem exteriorColumnObstruction {valid g p} (hm : Minimal valid g p) {x} (hx : p x)
    (column : ∀ h, valid h → ∀ i j : Cell, i.2 = j.2 → h i = h j → i = j)
    (blocked : ∀ h, valid h → Agrees (Erase p x) g h → h x ≠ g x →
      ∃ j, p j ∧ j ≠ x ∧ j.2 = x.2 ∧ g j = h x) : False := by
  obtain ⟨h, vh, ah, changed⟩ := erasedWitness hm hx
  obtain ⟨j, hj, ne, same, value⟩ := blocked h vh ah changed
  exact ne (column h vh j x same ((ah j ⟨hj, ne⟩).trans value))

/-- A horizontal witness restricted to the native row needs a vertical
witness coming from a different column in that same row. -/
theorem rowOnlyNeedsStraight {x y : Cell} {H V : Cell → Prop}
    (ne : y ≠ x) (hy : H y) (vy : V y)
    (fixed : ∀ z, H z → z.1 = x.1) :
    ∃ z, V z ∧ z.2 ≠ x.2 ∧ z.1 = x.1 := by
  have row := fixed y hy
  exact ⟨y, vy, fun col => ne (Prod.ext row col), row⟩

/-- Distinct clues requiring a straight witness remain distinct when counted
among the clues for which that witness is possible. -/
theorem injectClues {ι : Type} (E W : ι → Prop) (h : ∀ x, E x → W x) :
    ∃ f : {x // E x} → {x // W x}, ∀ a b, f a = f b → a = b := by
  refine ⟨fun x => ⟨x.val, h x.val x.property⟩, ?_⟩
  intro a b eq
  exact Subtype.ext (congrArg (fun z : {x // W x} => z.val) eq)

/-- Erasing more retained clues preserves an existing alternative. -/
theorem weakenErasure {allowed : Grid → Prop} {g h : Grid} {p q : Mask} {x}
    (sub : ∀ z, p z → q z) (vh : allowed h) (ag : Agrees (Erase q x) g h)
    (changed : h x ≠ g x) :
    ∃ f, allowed f ∧ Agrees (Erase p x) g f ∧ f x ≠ g x := by
  exact ⟨h, vh, fun z hz => ag z ⟨sub z hz.1, hz.2⟩, changed⟩

end SudokuExteriorClues

#print axioms SudokuExteriorClues.sharedIncoming
#print axioms SudokuExteriorClues.exteriorColumnObstruction

#print axioms SudokuExteriorClues.rowOnlyNeedsStraight
#print axioms SudokuExteriorClues.injectClues
#print axioms SudokuExteriorClues.weakenErasure
