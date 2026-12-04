import ChessPawnOrder

namespace ChessPawnOrder
open OMA.S_wp_first_move_advantage_in_chess ChessRestart ChessOpeningReturns
set_option maxHeartbeats 3200000
set_option maxRecDepth 16384

private theorem batch00 : ∀ i j : Fin 16, certificate i 0 j = true := by decide +kernel
private theorem batch01 : ∀ i j : Fin 16, certificate i 1 j = true := by decide +kernel
private theorem batch02 : ∀ i j : Fin 16, certificate i 2 j = true := by decide +kernel
private theorem batch03 : ∀ i j : Fin 16, certificate i 3 j = true := by decide +kernel
private theorem batch04 : ∀ i j : Fin 16, certificate i 4 j = true := by decide +kernel
private theorem batch05 : ∀ i j : Fin 16, certificate i 5 j = true := by decide +kernel
private theorem batch06 : ∀ i j : Fin 16, certificate i 6 j = true := by decide +kernel
private theorem batch07 : ∀ i j : Fin 16, certificate i 7 j = true := by decide +kernel
private theorem batch08 : ∀ i j : Fin 16, certificate i 8 j = true := by decide +kernel
private theorem batch09 : ∀ i j : Fin 16, certificate i 9 j = true := by decide +kernel
private theorem batch10 : ∀ i j : Fin 16, certificate i 10 j = true := by decide +kernel
private theorem batch11 : ∀ i j : Fin 16, certificate i 11 j = true := by decide +kernel
private theorem batch12 : ∀ i j : Fin 16, certificate i 12 j = true := by decide +kernel
private theorem batch13 : ∀ i j : Fin 16, certificate i 13 j = true := by decide +kernel
private theorem batch14 : ∀ i j : Fin 16, certificate i 14 j = true := by decide +kernel
private theorem batch15 : ∀ i j : Fin 16, certificate i 15 j = true := by decide +kernel
private theorem batch16 : ∀ i j : Fin 16, certificate i 16 j = true := by decide +kernel
private theorem batch17 : ∀ i j : Fin 16, certificate i 17 j = true := by decide +kernel
private theorem batch18 : ∀ i j : Fin 16, certificate i 18 j = true := by decide +kernel
private theorem batch19 : ∀ i j : Fin 16, certificate i 19 j = true := by decide +kernel

theorem table (i j : Fin 16) (b : Fin 20) : certificate i b j = true := by
  fin_cases b
  · exact batch00 i j
  · exact batch01 i j
  · exact batch02 i j
  · exact batch03 i j
  · exact batch04 i j
  · exact batch05 i j
  · exact batch06 i j
  · exact batch07 i j
  · exact batch08 i j
  · exact batch09 i j
  · exact batch10 i j
  · exact batch11 i j
  · exact batch12 i j
  · exact batch13 i j
  · exact batch14 i j
  · exact batch15 i j
  · exact batch16 i j
  · exact batch17 i j
  · exact batch18 i j
  · exact batch19 i j

theorem interchange (i j : Fin 16) (b : Fin 20) (diff : (pawn i).src.1 ≠ (pawn j).src.1)
    (c : Color) : Safe c (line i b j) ↔ Safe c (line j b i) :=
  from_cert i j b diff (table i j b) (table j i b) c

def paths := (List.finRange 16).flatMap fun i => (List.finRange 20).flatMap fun b =>
  ((List.finRange 16).filter (fun j => decide ((pawn i).src.1 ≠ (pawn j).src.1))).map (fun j => (i,b,j))

def representatives := paths.filter (fun ij => decide (ij.1.val < ij.2.2.val))

set_option maxRecDepth 131072 in
theorem census_order : paths.length = 4480 ∧ representatives.length = 2240 := by decide +kernel

/-- Each indexed three-ply opening in this family has the nonloss value of
one representative with a smaller first pawn index. -/
theorem representatives_suffice (c : Color) :
    (∀ i b j, (pawn i).src.1 ≠ (pawn j).src.1 → Safe c (line i b j)) ↔
    (∀ (i : Fin 16) (b : Fin 20) (j : Fin 16), i.val < j.val → (pawn i).src.1 ≠ (pawn j).src.1 → Safe c (line i b j)) := by
  constructor
  · intro h i b j _ diff
    exact h i b j diff
  · intro h i b j diff
    rcases lt_trichotomy i.val j.val with l | eq | r
    · exact h i b j l diff
    · have e : i = j := Fin.ext eq
      exact (diff (e ▸ rfl)).elim
    · exact (interchange i j b diff c).mpr (h j b i r diff.symm)

#print axioms interchange
#print axioms representatives_suffice
#print axioms census_order
end ChessPawnOrder
