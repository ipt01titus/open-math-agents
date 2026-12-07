import ChessG5FrontierRow0
import ChessG5FrontierRow1
import ChessG5FrontierRow2
import ChessG5FrontierRow3
import ChessG5FrontierRow4
import ChessG5FrontierRow5
import ChessG5FrontierRow6
import ChessG5FrontierRow7
import ChessG5FrontierRow8
import ChessG5FrontierRow9
import ChessG5FrontierRow10
import ChessG5FrontierRow11
import ChessG5FrontierRow12
import ChessG5FrontierRow13
import ChessG5FrontierRow14
import ChessG5FrontierRow15
import ChessG5FrontierRow16
import ChessG5FrontierRow17
import ChessG5FrontierRow18
import ChessG5FrontierRow19
namespace ChessG5Frontier
open OMA.S_wp_first_move_advantage_in_chess ChessOpeningFrontier ChessFrontierBranches ChessPawnRepairs
open ChessRestart ChessTwentyMinimum ChessPawnScores ChessOpeningValueTable
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
theorem sufficient (h : Obligations .black table) : type_of% @OMA.S_wp_first_move_advantage_in_chess.main := by
  apply actualRoot 6
  intro p hp
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hp
  have zero : ∀ j : Opening, (cell j (d 6)).clock = 0 := by decide +kernel
  have safe : Safe .black (cell i (d 6)) := by
    fin_cases i
    · change Safe .black (cell 0 (d 6))
      apply ChessOpeningFrontier.sound .black table h 2 _ ChessG5FrontierRow0.tree
      rw [ChessG5FrontierRow0.correct,zero]
      exact ChessFastFrontier.transfer _ _ _ _ _ _ ChessG5FrontierRow0.checked
    · change Safe .black (cell 1 (d 6))
      apply ChessOpeningFrontier.sound .black table h 2 _ ChessG5FrontierRow1.tree
      rw [ChessG5FrontierRow1.correct,zero]
      exact ChessFastFrontier.transfer _ _ _ _ _ _ ChessG5FrontierRow1.checked
    · change Safe .black (cell 2 (d 6))
      apply ChessOpeningFrontier.sound .black table h 2 _ ChessG5FrontierRow2.tree
      rw [ChessG5FrontierRow2.correct,zero]
      exact ChessFastFrontier.transfer _ _ _ _ _ _ ChessG5FrontierRow2.checked
    · change Safe .black (cell 3 (d 6))
      apply ChessOpeningFrontier.sound .black table h 2 _ ChessG5FrontierRow3.tree
      rw [ChessG5FrontierRow3.correct,zero]
      exact ChessFastFrontier.transfer _ _ _ _ _ _ ChessG5FrontierRow3.checked
    · change Safe .black (cell 4 (d 6))
      apply ChessOpeningFrontier.sound .black table h 2 _ ChessG5FrontierRow4.tree
      rw [ChessG5FrontierRow4.correct,zero]
      exact ChessFastFrontier.transfer _ _ _ _ _ _ ChessG5FrontierRow4.checked
    · change Safe .black (cell 5 (d 6))
      apply ChessOpeningFrontier.sound .black table h 2 _ ChessG5FrontierRow5.tree
      rw [ChessG5FrontierRow5.correct,zero]
      exact ChessFastFrontier.transfer _ _ _ _ _ _ ChessG5FrontierRow5.checked
    · change Safe .black (cell 6 (d 6))
      apply ChessOpeningFrontier.sound .black table h 2 _ ChessG5FrontierRow6.tree
      rw [ChessG5FrontierRow6.correct,zero]
      exact ChessFastFrontier.transfer _ _ _ _ _ _ ChessG5FrontierRow6.checked
    · change Safe .black (cell 7 (d 6))
      apply ChessOpeningFrontier.sound .black table h 2 _ ChessG5FrontierRow7.tree
      rw [ChessG5FrontierRow7.correct,zero]
      exact ChessFastFrontier.transfer _ _ _ _ _ _ ChessG5FrontierRow7.checked
    · change Safe .black (cell 8 (d 6))
      apply ChessOpeningFrontier.sound .black table h 2 _ ChessG5FrontierRow8.tree
      rw [ChessG5FrontierRow8.correct,zero]
      exact ChessFastFrontier.transfer _ _ _ _ _ _ ChessG5FrontierRow8.checked
    · change Safe .black (cell 9 (d 6))
      apply ChessOpeningFrontier.sound .black table h 2 _ ChessG5FrontierRow9.tree
      rw [ChessG5FrontierRow9.correct,zero]
      exact ChessFastFrontier.transfer _ _ _ _ _ _ ChessG5FrontierRow9.checked
    · change Safe .black (cell 10 (d 6))
      apply ChessOpeningFrontier.sound .black table h 2 _ ChessG5FrontierRow10.tree
      rw [ChessG5FrontierRow10.correct,zero]
      exact ChessFastFrontier.transfer _ _ _ _ _ _ ChessG5FrontierRow10.checked
    · change Safe .black (cell 11 (d 6))
      apply ChessOpeningFrontier.sound .black table h 2 _ ChessG5FrontierRow11.tree
      rw [ChessG5FrontierRow11.correct,zero]
      exact ChessFastFrontier.transfer _ _ _ _ _ _ ChessG5FrontierRow11.checked
    · change Safe .black (cell 12 (d 6))
      apply ChessOpeningFrontier.sound .black table h 2 _ ChessG5FrontierRow12.tree
      rw [ChessG5FrontierRow12.correct,zero]
      exact ChessFastFrontier.transfer _ _ _ _ _ _ ChessG5FrontierRow12.checked
    · change Safe .black (cell 13 (d 6))
      apply ChessOpeningFrontier.sound .black table h 2 _ ChessG5FrontierRow13.tree
      rw [ChessG5FrontierRow13.correct,zero]
      exact ChessFastFrontier.transfer _ _ _ _ _ _ ChessG5FrontierRow13.checked
    · change Safe .black (cell 14 (d 6))
      apply ChessOpeningFrontier.sound .black table h 2 _ ChessG5FrontierRow14.tree
      rw [ChessG5FrontierRow14.correct,zero]
      exact ChessFastFrontier.transfer _ _ _ _ _ _ ChessG5FrontierRow14.checked
    · change Safe .black (cell 15 (d 6))
      apply ChessOpeningFrontier.sound .black table h 2 _ ChessG5FrontierRow15.tree
      rw [ChessG5FrontierRow15.correct,zero]
      exact ChessFastFrontier.transfer _ _ _ _ _ _ ChessG5FrontierRow15.checked
    · change Safe .black (cell 16 (d 6))
      apply ChessOpeningFrontier.sound .black table h 2 _ ChessG5FrontierRow16.tree
      rw [ChessG5FrontierRow16.correct,zero]
      exact ChessFastFrontier.transfer _ _ _ _ _ _ ChessG5FrontierRow16.checked
    · change Safe .black (cell 17 (d 6))
      apply ChessOpeningFrontier.sound .black table h 2 _ ChessG5FrontierRow17.tree
      rw [ChessG5FrontierRow17.correct,zero]
      exact ChessFastFrontier.transfer _ _ _ _ _ _ ChessG5FrontierRow17.checked
    · change Safe .black (cell 18 (d 6))
      apply ChessOpeningFrontier.sound .black table h 2 _ ChessG5FrontierRow18.tree
      rw [ChessG5FrontierRow18.correct,zero]
      exact ChessFastFrontier.transfer _ _ _ _ _ _ ChessG5FrontierRow18.checked
    · change Safe .black (cell 19 (d 6))
      apply ChessOpeningFrontier.sound .black table h 2 _ ChessG5FrontierRow19.tree
      rw [ChessG5FrontierRow19.correct,zero]
      exact ChessFastFrontier.transfer _ _ _ _ _ _ ChessG5FrontierRow19.checked
  change points (cell i (d 6)) ≤ 1
  classical
  by_cases good : Safe .white (cell i (d 6)) <;> simp [points,safe,good]
theorem of_computation (h : ChessFrontierExact.allSafe .black table 267 = true) : type_of% @OMA.S_wp_first_move_advantage_in_chess.main := sufficient (ChessFrontierExact.fromAll outside h)
#print axioms sufficient
#print axioms of_computation
end ChessG5Frontier
