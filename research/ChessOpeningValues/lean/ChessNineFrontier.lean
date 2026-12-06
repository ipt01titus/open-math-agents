import ChessFiniteFrontier
import ChessPawnHorizons
import ChessE5CoverRoot
namespace ChessNineFrontier
open OMA.S_wp_first_move_advantage_in_chess ChessPawnRepairs ChessPawnScores ChessOpeningFrontier ChessClockSearch ChessFiniteFrontier ChessE5CoverData
set_option maxHeartbeats 9600000
set_option maxRecDepth 8192
private theorem fromSafe {p : Position} {k n : Nat} (good : ChessRestart.Safe .black ⟨p,k,[]⟩) : test .black n p k ≠ true :=
  fun yes => (ChessClockRoot.fresh .black p k).mp good (ChessClockSearch.sound yes)
theorem fill (base : Nat) (rest : Excludes .black base pending) : Excludes .black base full := by
  intro i p k yes
  unfold full at yes
  split at yes
  · exact rest i p k yes
  · cases h : i-265 with
    | zero => simp [h] at yes; obtain ⟨rfl,rfl⟩ := yes; exact fromSafe known0
    | succ n => cases n with
      | zero => simp [h] at yes; obtain ⟨rfl,rfl⟩ := yes; exact fromSafe known1
      | succ n => cases n with
        | zero => simp [h] at yes; obtain ⟨rfl,rfl⟩ := yes; exact fromSafe known2
        | succ n => cases n with
          | zero => simp [h] at yes; obtain ⟨rfl,rfl⟩ := yes; exact fromSafe known3
          | succ n => simp [h] at yes

def policy : Opening → Tree := ![ChessE5CoverRow0.tree, ChessE5CoverRow1.tree, ChessE5CoverRow2.tree, ChessE5CoverRow3.tree, ChessE5CoverRow4.tree, ChessE5CoverRow5.tree, ChessE5CoverRow6.tree, ChessE5CoverRow7.tree, ChessE5CoverRow8.tree, ChessE5CoverRow9.tree, ChessE5CoverRow10.tree, ChessE5CoverRow11.tree, ChessE5CoverRow12.tree, ChessE5CoverRow13.tree, ChessE5CoverRow14.tree, ChessE5CoverRow15.tree, ChessE5CoverRow16.tree, ChessE5CoverRow17.tree, ChessE5CoverRow18.tree, ChessE5CoverRow19.tree]
private def checked (u : Opening) : Bool :=
  shape 2 (policy u) && ChessFastFrontier.run .black full 2 (direct 4 u).pos 0 (policy u)
private theorem row0 : checked 0 = true := by decide +kernel
private theorem row1 : checked 1 = true := by decide +kernel
private theorem row2 : checked 2 = true := by decide +kernel
private theorem row3 : checked 3 = true := by decide +kernel
private theorem row4 : checked 4 = true := by decide +kernel
private theorem row5 : checked 5 = true := by decide +kernel
private theorem row6 : checked 6 = true := by decide +kernel
private theorem row7 : checked 7 = true := by decide +kernel
private theorem row8 : checked 8 = true := by decide +kernel
private theorem row9 : checked 9 = true := by decide +kernel
private theorem row10 : checked 10 = true := by decide +kernel
private theorem row11 : checked 11 = true := by decide +kernel
private theorem row12 : checked 12 = true := by decide +kernel
private theorem row13 : checked 13 = true := by decide +kernel
private theorem row14 : checked 14 = true := by decide +kernel
private theorem row15 : checked 15 = true := by decide +kernel
private theorem row16 : checked 16 = true := by decide +kernel
private theorem row17 : checked 17 = true := by decide +kernel
private theorem row18 : checked 18 = true := by decide +kernel
private theorem row19 : checked 19 = true := by decide +kernel
private theorem allChecked (u : Opening) : checked u = true := by
  fin_cases u
  · exact row0
  · exact row1
  · exact row2
  · exact row3
  · exact row4
  · exact row5
  · exact row6
  · exact row7
  · exact row8
  · exact row9
  · exact row10
  · exact row11
  · exact row12
  · exact row13
  · exact row14
  · exact row15
  · exact row16
  · exact row17
  · exact row18
  · exact row19
theorem throughNine (noMate : ∀ i p k, pending i = some (p,k) → ¬BoardMate .black 14 p) :
    ChessBoundedSearch.Held .black 18 initial ∧ ChessBoundedSearch.Held .white 19 initial := by
  have table : Excludes .black 14 full := fill 14 (fun i p k row y => noMate i p k row (boardNecessary y))
  apply ChessPawnHorizons.throughNine
  intro u
  obtain ⟨sh,tested⟩ := Bool.and_eq_true_iff.mp (allChecked u)
  exact bound .black 14 full table 2 (direct 4 u).pos 0 (policy u) sh (ChessFastFrontier.transfer _ _ _ _ _ _ tested)
#print axioms throughNine
end ChessNineFrontier
