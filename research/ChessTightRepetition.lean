import ChessRepetitionSpacing

namespace ChessTightRepetition
open OMA.S_wp_first_move_advantage_in_chess ChessRepetitionSpacing ChessReachableHistory

private theorem tail {a : Position} {xs : List Position} (h : Linked (a :: xs)) : Linked xs := by
  cases xs with
  | nil => trivial
  | cons b ys => exact h.2

private theorem linkedPrefix (xs ys : List Position) (h : Linked (xs ++ ys)) : Linked xs := by
  induction xs with
  | nil => trivial
  | cons a xs ih =>
    cases xs with
    | nil => trivial
    | cons b zs => exact ⟨h.1,ih h.2⟩

private theorem suffix (xs ys : List Position) (h : Linked (xs ++ ys)) : Linked ys := by
  induction xs with
  | nil => exact h
  | cons a xs ih => exact ih (tail h)

private theorem addVisits (p : Position) (xs ys : List Position) :
    visits p (xs ++ ys) = visits p xs + visits p ys := by
  classical
  unfold visits
  rw [List.filter_append,List.length_append]

/-- At the earliest possible k-th occurrence, every fourth board must coincide
with the repeated position. The lists on either side of the marked board have
length divisible by four. This also applies when that board is an endpoint. -/
theorem marker {p q : Position} {xs ys : List Position} {i j : Nat}
    (chain : Linked (xs ++ q :: ys)) (left : xs.length = 4*i) (right : ys.length = 4*j)
    (many : i+j+1 ≤ visits p (xs ++ q :: ys)) : Same p q := by
  classical
  have a := bound p xs (linkedPrefix xs _ chain)
  have b := bound p ys (tail (suffix xs _ chain))
  rw [addVisits,visits_cons] at many
  by_contra absent
  rw [if_neg absent] at many
  omega

#print axioms marker
end ChessTightRepetition
