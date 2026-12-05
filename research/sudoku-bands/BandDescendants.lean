import OMAStatements.S_wp_how_many_puzzles_with_exactly_one_solution_are_minimal

/-! Essential givens in a prescribed region survive minimization. -/
namespace SudokuBandDescendants
open OMA.S_wp_how_many_puzzles_with_exactly_one_solution_are_minimal

def Subpuzzle (q p : Puzzle) : Prop := ∀ x d, q x = some d → p x = some d

private theorem inherits {q p : Puzzle} {g : Grid} (sub : Subpuzzle q p) (h : IsSolution p g) :
    IsSolution q g := ⟨h.1, fun x d e => h.2 x d (sub x d e)⟩

private theorem erased_sub (p : Puzzle) (x : Cell) : Subpuzzle (eraseClue p x) p := by
  intro y d h
  by_cases eq : y = x
  · subst y
    simp [eraseClue] at h
  · simpa [eraseClue, Function.update_of_ne eq] using h

private def support (p : Puzzle) : Finset Cell := Finset.univ.filter fun x => (p x).isSome

/-- Every uniquely completable puzzle has a minimal uniquely completable descendant. -/
theorem minimal_descendant (p : Puzzle) (hp : IsProper p) : ∃ q, Subpuzzle q p ∧ IsMinimal q := by
  classical
  suffices aux : ∀ n : ℕ, ∀ b : Puzzle, (support b).card = n → IsProper b →
        ∃ q, Subpuzzle q b ∧ IsMinimal q from aux _ p rfl hp
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro b count proper
    by_cases minimal : IsMinimal b
    · exact ⟨b, fun _ _ e => e, minimal⟩
    · have step : ∃ x, b x ≠ none ∧ IsProper (eraseClue b x) := by
        by_contra! no
        exact minimal ⟨proper, no⟩
      obtain ⟨x, occupied, next⟩ := step
      have shrinks : support (eraseClue b x) = (support b).erase x := by
        ext y
        simp only [support, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases eq : y = x
        · subst y
          simp [eraseClue]
        · simp [eraseClue, eq]
      have mem : x ∈ support b := by cases e : b x <;> simp_all [support]
      have smaller : (support (eraseClue b x)).card < n := by
        rw [shrinks, ← count]
        exact Finset.card_erase_lt_of_mem mem
      obtain ⟨q, sub, hq⟩ := ih _ smaller _ rfl next
      exact ⟨q, fun y d e => erased_sub b x y d (sub y d e), hq⟩

/-- A second completion after deleting x forces every proper subpuzzle to keep x. -/
theorem forced_clue {p q : Puzzle} {g h : Grid} {x : Cell}
    (sub : Subpuzzle q p) (unique : IsProper q) (original : IsSolution p g)
    (alternative : IsSolution (eraseClue p x) h) (differs : h x ≠ g x) :
    q x = some (g x) := by
  cases e : q x with
  | some d => rw [original.2 x d (sub x d e)]
  | none =>
    exfalso
    have agrees : IsSolution q h := by
      refine ⟨alternative.1, ?_⟩
      intro y d clue
      by_cases same : y = x
      · subst y
        simp [e] at clue
      · exact alternative.2 y d (by simpa [eraseClue, Function.update_of_ne same] using sub y d clue)
    exact differs (congrFun (unique.unique agrees (inherits sub original)) x)

/-- If every given in a region admits an erasure witness, minimization leaves the
whole restriction intact. Distinct prescriptions in that region have disjoint descendants. -/
theorem region_preserved {p q : Puzzle} {g : Grid} {region : Set Cell}
    (sub : Subpuzzle q p) (unique : IsProper q) (original : IsSolution p g)
    (witness : ∀ x ∈ region, p x ≠ none → ∃ h, IsSolution (eraseClue p x) h ∧ h x ≠ g x) :
    ∀ x ∈ region, q x = p x := by
  intro x hx
  cases e : p x with
  | none => cases v : q x with
            | none => rfl
            | some d => have bad := sub x d v
                        rw [e] at bad
                        contradiction
  | some d =>
    obtain ⟨h, hh, change⟩ := witness x hx (by simp [e])
    rw [forced_clue sub unique original hh change, original.2 x d e]

/-- The clues of a puzzle lying in a region. -/
def restrictTo (p : Puzzle) (region : Finset Cell) : Puzzle :=
  fun x => if x ∈ region then p x else none

/-- Fillings considered by the band enumeration fix the complement pointwise. -/
def ChangesOnly (region : Finset Cell) (g h : Grid) : Prop :=
  ∀ x, x ∉ region → h x = g x

theorem solution_iff_restriction {p : Puzzle} {g h : Grid} {region : Finset Cell}
    (original : IsSolution p g) (outside : ChangesOnly region g h) :
    IsSolution p h ↔ IsSolution (restrictTo p region) h := by
  constructor
  · intro full
    refine ⟨full.1, ?_⟩
    intro x d clue
    by_cases inside : x ∈ region
    · exact full.2 x d (by simpa [restrictTo, inside] using clue)
    · simp [restrictTo, inside] at clue
  · intro localSol
    refine ⟨localSol.1, ?_⟩
    intro x d clue
    by_cases inside : x ∈ region
    · exact localSol.2 x d (by simpa [restrictTo, inside] using clue)
    · exact (outside x inside).trans (original.2 x d clue)

theorem region_unique_of_proper {p : Puzzle} {g h : Grid} {region : Finset Cell}
    (proper : IsProper p) (original : IsSolution p g) (outside : ChangesOnly region g h)
    (localSol : IsSolution (restrictTo p region) h) : h = g :=
  proper.unique ((solution_iff_restriction original outside).mpr localSol) original

theorem erase_witness_iff {p : Puzzle} {g : Grid} (region : Finset Cell) (x : Cell)
    (original : IsSolution p g) :
    (∃ h, ChangesOnly region g h ∧ IsSolution (eraseClue p x) h ∧ h ≠ g) ↔
    (∃ h, ChangesOnly region g h ∧ IsSolution (restrictTo (eraseClue p x) region) h ∧ h ≠ g) := by
  have erased := inherits (erased_sub p x) original
  constructor
  · rintro ⟨h, outside, sol, ne⟩
    exact ⟨h, outside, (solution_iff_restriction erased outside).mp sol, ne⟩
  · rintro ⟨h, outside, sol, ne⟩
    exact ⟨h, outside, (solution_iff_restriction erased outside).mpr sol, ne⟩

end SudokuBandDescendants
#print axioms SudokuBandDescendants.minimal_descendant
#print axioms SudokuBandDescendants.forced_clue
#print axioms SudokuBandDescendants.region_preserved
#print axioms SudokuBandDescendants.region_unique_of_proper
#print axioms SudokuBandDescendants.erase_witness_iff
