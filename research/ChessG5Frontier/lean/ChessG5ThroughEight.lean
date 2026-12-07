import ChessG5FrontierRoot
import ChessFiniteFrontier
import ChessPawnHorizons
namespace ChessG5Frontier
open OMA.S_wp_first_move_advantage_in_chess ChessPawnRepairs ChessPawnScores ChessOpeningFrontier ChessFiniteFrontier
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
theorem throughEight (noMate : ∀ i p k, table i = some (p,k) → ¬BoardMate .black 12 p) :
    ChessBoundedSearch.Held .black 16 initial ∧ ChessBoundedSearch.Held .white 17 initial := by
  have row_eq (u : Opening) : cell u (d 6) = direct 6 u := by
    rw [cell_eq]; change ChessPairIndex.start (20*u.val + (singleIndex 6+1)) = _; rw [← Nat.add_assoc]; rfl
  have tab : Excludes .black 12 table := fun i p k row y => noMate i p k row (boardNecessary y)
  apply ChessPawnHorizons.transfer 6 14
  intro u
  rw [← row_eq u]
  fin_cases u
  · change ChessClockSearch.test .black 14 (cell 0 (d 6)).pos 0 ≠ true
    rw [ChessG5FrontierRow0.correct]
    exact bound .black 12 table tab 2 ChessG5FrontierRow0.root 0 ChessG5FrontierRow0.tree (by decide +kernel) (ChessFastFrontier.transfer _ _ _ _ _ _ ChessG5FrontierRow0.checked)
  · change ChessClockSearch.test .black 14 (cell 1 (d 6)).pos 0 ≠ true
    rw [ChessG5FrontierRow1.correct]
    exact bound .black 12 table tab 2 ChessG5FrontierRow1.root 0 ChessG5FrontierRow1.tree (by decide +kernel) (ChessFastFrontier.transfer _ _ _ _ _ _ ChessG5FrontierRow1.checked)
  · change ChessClockSearch.test .black 14 (cell 2 (d 6)).pos 0 ≠ true
    rw [ChessG5FrontierRow2.correct]
    exact bound .black 12 table tab 2 ChessG5FrontierRow2.root 0 ChessG5FrontierRow2.tree (by decide +kernel) (ChessFastFrontier.transfer _ _ _ _ _ _ ChessG5FrontierRow2.checked)
  · change ChessClockSearch.test .black 14 (cell 3 (d 6)).pos 0 ≠ true
    rw [ChessG5FrontierRow3.correct]
    exact bound .black 12 table tab 2 ChessG5FrontierRow3.root 0 ChessG5FrontierRow3.tree (by decide +kernel) (ChessFastFrontier.transfer _ _ _ _ _ _ ChessG5FrontierRow3.checked)
  · change ChessClockSearch.test .black 14 (cell 4 (d 6)).pos 0 ≠ true
    rw [ChessG5FrontierRow4.correct]
    exact bound .black 12 table tab 2 ChessG5FrontierRow4.root 0 ChessG5FrontierRow4.tree (by decide +kernel) (ChessFastFrontier.transfer _ _ _ _ _ _ ChessG5FrontierRow4.checked)
  · change ChessClockSearch.test .black 14 (cell 5 (d 6)).pos 0 ≠ true
    rw [ChessG5FrontierRow5.correct]
    exact bound .black 12 table tab 2 ChessG5FrontierRow5.root 0 ChessG5FrontierRow5.tree (by decide +kernel) (ChessFastFrontier.transfer _ _ _ _ _ _ ChessG5FrontierRow5.checked)
  · change ChessClockSearch.test .black 14 (cell 6 (d 6)).pos 0 ≠ true
    rw [ChessG5FrontierRow6.correct]
    exact bound .black 12 table tab 2 ChessG5FrontierRow6.root 0 ChessG5FrontierRow6.tree (by decide +kernel) (ChessFastFrontier.transfer _ _ _ _ _ _ ChessG5FrontierRow6.checked)
  · change ChessClockSearch.test .black 14 (cell 7 (d 6)).pos 0 ≠ true
    rw [ChessG5FrontierRow7.correct]
    exact bound .black 12 table tab 2 ChessG5FrontierRow7.root 0 ChessG5FrontierRow7.tree (by decide +kernel) (ChessFastFrontier.transfer _ _ _ _ _ _ ChessG5FrontierRow7.checked)
  · change ChessClockSearch.test .black 14 (cell 8 (d 6)).pos 0 ≠ true
    rw [ChessG5FrontierRow8.correct]
    exact bound .black 12 table tab 2 ChessG5FrontierRow8.root 0 ChessG5FrontierRow8.tree (by decide +kernel) (ChessFastFrontier.transfer _ _ _ _ _ _ ChessG5FrontierRow8.checked)
  · change ChessClockSearch.test .black 14 (cell 9 (d 6)).pos 0 ≠ true
    rw [ChessG5FrontierRow9.correct]
    exact bound .black 12 table tab 2 ChessG5FrontierRow9.root 0 ChessG5FrontierRow9.tree (by decide +kernel) (ChessFastFrontier.transfer _ _ _ _ _ _ ChessG5FrontierRow9.checked)
  · change ChessClockSearch.test .black 14 (cell 10 (d 6)).pos 0 ≠ true
    rw [ChessG5FrontierRow10.correct]
    exact bound .black 12 table tab 2 ChessG5FrontierRow10.root 0 ChessG5FrontierRow10.tree (by decide +kernel) (ChessFastFrontier.transfer _ _ _ _ _ _ ChessG5FrontierRow10.checked)
  · change ChessClockSearch.test .black 14 (cell 11 (d 6)).pos 0 ≠ true
    rw [ChessG5FrontierRow11.correct]
    exact bound .black 12 table tab 2 ChessG5FrontierRow11.root 0 ChessG5FrontierRow11.tree (by decide +kernel) (ChessFastFrontier.transfer _ _ _ _ _ _ ChessG5FrontierRow11.checked)
  · change ChessClockSearch.test .black 14 (cell 12 (d 6)).pos 0 ≠ true
    rw [ChessG5FrontierRow12.correct]
    exact bound .black 12 table tab 2 ChessG5FrontierRow12.root 0 ChessG5FrontierRow12.tree (by decide +kernel) (ChessFastFrontier.transfer _ _ _ _ _ _ ChessG5FrontierRow12.checked)
  · change ChessClockSearch.test .black 14 (cell 13 (d 6)).pos 0 ≠ true
    rw [ChessG5FrontierRow13.correct]
    exact bound .black 12 table tab 2 ChessG5FrontierRow13.root 0 ChessG5FrontierRow13.tree (by decide +kernel) (ChessFastFrontier.transfer _ _ _ _ _ _ ChessG5FrontierRow13.checked)
  · change ChessClockSearch.test .black 14 (cell 14 (d 6)).pos 0 ≠ true
    rw [ChessG5FrontierRow14.correct]
    exact bound .black 12 table tab 2 ChessG5FrontierRow14.root 0 ChessG5FrontierRow14.tree (by decide +kernel) (ChessFastFrontier.transfer _ _ _ _ _ _ ChessG5FrontierRow14.checked)
  · change ChessClockSearch.test .black 14 (cell 15 (d 6)).pos 0 ≠ true
    rw [ChessG5FrontierRow15.correct]
    exact bound .black 12 table tab 2 ChessG5FrontierRow15.root 0 ChessG5FrontierRow15.tree (by decide +kernel) (ChessFastFrontier.transfer _ _ _ _ _ _ ChessG5FrontierRow15.checked)
  · change ChessClockSearch.test .black 14 (cell 16 (d 6)).pos 0 ≠ true
    rw [ChessG5FrontierRow16.correct]
    exact bound .black 12 table tab 2 ChessG5FrontierRow16.root 0 ChessG5FrontierRow16.tree (by decide +kernel) (ChessFastFrontier.transfer _ _ _ _ _ _ ChessG5FrontierRow16.checked)
  · change ChessClockSearch.test .black 14 (cell 17 (d 6)).pos 0 ≠ true
    rw [ChessG5FrontierRow17.correct]
    exact bound .black 12 table tab 2 ChessG5FrontierRow17.root 0 ChessG5FrontierRow17.tree (by decide +kernel) (ChessFastFrontier.transfer _ _ _ _ _ _ ChessG5FrontierRow17.checked)
  · change ChessClockSearch.test .black 14 (cell 18 (d 6)).pos 0 ≠ true
    rw [ChessG5FrontierRow18.correct]
    exact bound .black 12 table tab 2 ChessG5FrontierRow18.root 0 ChessG5FrontierRow18.tree (by decide +kernel) (ChessFastFrontier.transfer _ _ _ _ _ _ ChessG5FrontierRow18.checked)
  · change ChessClockSearch.test .black 14 (cell 19 (d 6)).pos 0 ≠ true
    rw [ChessG5FrontierRow19.correct]
    exact bound .black 12 table tab 2 ChessG5FrontierRow19.root 0 ChessG5FrontierRow19.tree (by decide +kernel) (ChessFastFrontier.transfer _ _ _ _ _ _ ChessG5FrontierRow19.checked)
#print axioms throughEight
end ChessG5Frontier
