import OMAStatements.S_wp_how_many_puzzles_with_exactly_one_solution_are_minimal

/-! A two-digit uniqueness criterion for the Sudoku model used by Left to Solve. -/
namespace SudokuCountBounds

open OMA.S_wp_how_many_puzzles_with_exactly_one_solution_are_minimal

/-- A union of connected components on the occurrences of two digits.
Two cells are adjacent when they share a row, column, or box. -/
def PairClosed (g : Grid) (a b : Digit) (S : Set Cell) : Prop :=
  ∀ x ∈ S, (g x = a ∨ g x = b) ∧
    ∀ y, SameGroup x y → (g y = a ∨ g y = b) → y ∈ S

private lemma sameGroup_symm {x y : Cell} (h : SameGroup x y) : SameGroup y x := by
  rcases h with h | h | ⟨hr, hc⟩
  · exact Or.inl h.symm
  · exact Or.inr (Or.inl h.symm)
  · exact Or.inr (Or.inr ⟨hr.symm, hc.symm⟩)

/-- Any proper puzzle meets each nonempty closed set of a pair of distinct digits,
even when some of the other seven digits are still missing. -/
theorem proper_hits_pair {p : Puzzle} {g : Grid} {a b : Digit}
    (hab : a ≠ b) (hg : IsSolution p g) (hp : IsProper p)
    {S : Set Cell} (hS : S.Nonempty) (closed : PairClosed g a b S) :
    ∃ x ∈ S, p x ≠ none := by
  classical
  by_contra missed
  have blank (x : Cell) (hx : x ∈ S) : p x = none := by
    by_contra h
    exact missed ⟨x, hx, h⟩
  let e := Equiv.swap a b
  let alt : Grid := fun x => if x ∈ S then e (g x) else g x
  have across (x y : Cell) (hx : x ∈ S) (hy : y ∉ S)
      (hne : x ≠ y) (peer : SameGroup x y) : e (g x) ≠ g y := by
    have outside : ¬ (g y = a ∨ g y = b) := fun h => hy ((closed x hx).2 y peer h)
    have fixed : e (g y) = g y :=
      Equiv.swap_apply_of_ne_of_ne (fun h => outside (.inl h)) (fun h => outside (.inr h))
    rw [← fixed]
    exact e.injective.ne (hg.1 x y hne peer)
  have halt : IsSolution p alt := by
    constructor
    · intro x y hne peer
      by_cases hx : x ∈ S <;> by_cases hy : y ∈ S
      · simpa only [alt, if_pos hx, if_pos hy] using e.injective.ne (hg.1 x y hne peer)
      · simpa only [alt, if_pos hx, if_neg hy] using across x y hx hy hne peer
      · simpa only [alt, if_neg hx, if_pos hy] using
          (across y x hy hx hne.symm (sameGroup_symm peer)).symm
      · simpa only [alt, if_neg hx, if_neg hy] using hg.1 x y hne peer
    · intro x d clue
      have hx : x ∉ S := fun h => by simp [blank x h] at clue
      simpa only [alt, if_neg hx] using hg.2 x d clue
  obtain ⟨_, _, unique⟩ := hp
  have equal : alt = g := (unique alt halt).trans (unique g hg).symm
  obtain ⟨z, hz⟩ := hS
  have changed : e (g z) ≠ g z := Equiv.swap_apply_ne_self_iff.mpr ⟨hab, (closed z hz).1⟩
  exact changed (by simpa only [alt, if_pos hz] using congrFun equal z)

private lemma row_injective {g : Grid} (valid : IsValidGrid g) (r : Digit) :
    Function.Injective (fun c : Digit => g (r,c)) := by
  intro i j h
  by_contra different
  exact valid (r,i) (r,j) (fun eq => different (congrArg Prod.snd eq)) (.inl rfl) h

/-- If all cells of the other seven digits are given, meeting every nonempty
closed set is also sufficient for the puzzle to have exactly one solution. -/
theorem proper_iff_hits_pair {p : Puzzle} {g : Grid} {a b : Digit}
    (hab : a ≠ b) (hg : IsSolution p g)
    (fixed : ∀ x, g x ≠ a → g x ≠ b → p x = some (g x)) :
    IsProper p ↔ ∀ S : Set Cell, S.Nonempty → PairClosed g a b S → ∃ x ∈ S, p x ≠ none := by
  classical
  constructor
  · exact fun hp _ hS closed => proper_hits_pair hab hg hp hS closed
  intro hits
  refine ⟨g, hg, ?_⟩
  intro h hh
  by_contra different
  let S : Set Cell := {x | h x ≠ g x}
  have changed : ∃ x, h x ≠ g x := by
    by_contra! equal
    exact different (funext equal)
  have original (x : Cell) (hx : x ∈ S) : g x = a ∨ g x = b := by
    by_contra! other
    exact hx (hh.2 x _ (fixed x other.1 other.2))
  have replacement (x : Cell) (hx : x ∈ S) : h x = a ∨ h x = b := by
    by_contra! other
    obtain ⟨j, hj⟩ := Finite.surjective_of_injective (row_injective hg.1 x.1) (h x)
    change g (x.1,j) = h x at hj
    have clue := fixed (x.1,j) (hj ▸ other.1) (hj ▸ other.2)
    have eq : h (x.1,j) = h (x.1,x.2) := (hh.2 _ _ clue).trans hj
    have pos := row_injective hh.1 x.1 eq
    exact hx (by simpa only [pos, Prod.mk.eta] using hj.symm)
  have closed : PairClosed g a b S := by
    intro x hx
    refine ⟨original x hx, ?_⟩
    intro y peer hy
    by_cases same : x = y
    · simpa only [← same] using hx
    have old_ne := hg.1 x y same peer
    have changed_x : h x ≠ g x := hx
    have new_eq : h x = g y := by
      rcases original x hx with ox | ox <;> rcases replacement x hx with nx | nx <;>
        rcases hy with oy | oy <;> grind
    exact fun equal => hh.1 x y same peer (new_eq.trans equal.symm)
  obtain ⟨x, hx, clue⟩ := hits S changed closed
  cases value : p x with
  | none => exact clue value
  | some d => exact hx ((hh.2 x d value).trans (hg.2 x d value).symm)

end SudokuCountBounds
