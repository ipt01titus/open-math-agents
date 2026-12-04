import ChessFifthMoveQuick

/-! Link the immediate 6.Qc8# in the historical 5...g5 example to a
nine-ply legal play with the exact game history from the starting position. -/
namespace ChessFifthMoveHistory
open OMA.S_wp_first_move_advantage_in_chess ChessCheckingMate ChessMoveDecisions ChessExecutable
open ChessFifthMoveBranches
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

/-- In the previously published long game Black chose 5...g5. White can end it immediately. -/
theorem published_choice_loses : Wins ChessPawnRoomLine.g10 := by
  have eq : game.next g7g5 = ChessPawnRoomLine.g10 := by
    apply ChessGuardedLine.eqGame
    · change play position g7g5 = ChessPawnRoomLine.p10
      apply ChessGuardedLine.eqPosition <;> decide
    · decide
    · rfl
  exact eq ▸ ChessFifthMoveQuick.win_g7g5

private theorem step1 : play ChessPawnRoomLine.p0 ChessPawnRoomLine.m1 = ChessPawnRoomLine.p1 := by apply ChessGuardedLine.eqPosition <;> decide
private theorem step2 : play ChessPawnRoomLine.p1 ChessPawnRoomLine.m2 = ChessPawnRoomLine.p2 := by apply ChessGuardedLine.eqPosition <;> decide
private theorem step3 : play ChessPawnRoomLine.p2 ChessPawnRoomLine.m3 = ChessPawnRoomLine.p3 := by apply ChessGuardedLine.eqPosition <;> decide
private theorem step4 : play ChessPawnRoomLine.p3 ChessPawnRoomLine.m4 = ChessPawnRoomLine.p4 := by apply ChessGuardedLine.eqPosition <;> decide
private theorem step5 : play ChessPawnRoomLine.p4 ChessPawnRoomLine.m5 = ChessPawnRoomLine.p5 := by apply ChessGuardedLine.eqPosition <;> decide
private theorem step6 : play ChessPawnRoomLine.p5 ChessPawnRoomLine.m6 = ChessPawnRoomLine.p6 := by apply ChessGuardedLine.eqPosition <;> decide
private theorem step7 : play ChessPawnRoomLine.p6 ChessPawnRoomLine.m7 = ChessPawnRoomLine.p7 := by apply ChessGuardedLine.eqPosition <;> decide
private theorem step8 : play ChessPawnRoomLine.p7 ChessPawnRoomLine.m8 = ChessPawnRoomLine.p8 := by apply ChessGuardedLine.eqPosition <;> decide
private theorem step9 : play ChessPawnRoomLine.p8 ChessPawnRoomLine.m9 = ChessPawnRoomLine.p9 := by apply ChessGuardedLine.eqPosition <;> decide
private theorem can9 : CanMate ChessPawnRoomLine.p9 := ChessFifthMoveQuick.mating_play
private theorem can8 : CanMate ChessPawnRoomLine.p8 := step_mate (by decide) step9 can9
private theorem can7 : CanMate ChessPawnRoomLine.p7 := step_mate (by decide) step8 can8
private theorem can6 : CanMate ChessPawnRoomLine.p6 := step_mate (by decide) step7 can7
private theorem can5 : CanMate ChessPawnRoomLine.p5 := step_mate (by decide) step6 can6
private theorem can4 : CanMate ChessPawnRoomLine.p4 := step_mate (by decide) step5 can5
private theorem can3 : CanMate ChessPawnRoomLine.p3 := step_mate (by decide) step4 can4
private theorem can2 : CanMate ChessPawnRoomLine.p2 := step_mate (by decide) step3 can3
private theorem can1 : CanMate ChessPawnRoomLine.p1 := step_mate (by decide) step2 can2
private theorem can0 : CanMate ChessPawnRoomLine.p0 := step_mate (by decide) step1 can1

/-- The complete nine-ply prefix from the standard starting game is live at every move. -/
theorem real_game : ChessPawnRoomLine.Played initial 9 game := by
  change ChessPawnRoomLine.Played ChessPawnRoomLine.g0 9 game
  apply ChessPawnRoomLine.Played.move (g := ChessPawnRoomLine.g0) ChessPawnRoomLine.m1 (live (g := ChessPawnRoomLine.g0) (m := ChessPawnRoomLine.m1) (by decide) can0 (by decide) (by decide)) (by decide)
  have next1 : ChessPawnRoomLine.g0.next ChessPawnRoomLine.m1 = ChessPawnRoomLine.g1 := ChessGuardedLine.eqGame step1 (by decide) rfl
  change ChessPawnRoomLine.Played (ChessPawnRoomLine.g0.next ChessPawnRoomLine.m1) 8 game
  rw [next1]
  apply ChessPawnRoomLine.Played.move (g := ChessPawnRoomLine.g1) ChessPawnRoomLine.m2 (live (g := ChessPawnRoomLine.g1) (m := ChessPawnRoomLine.m2) (by decide) can1 (by decide) (by decide)) (by decide)
  have next2 : ChessPawnRoomLine.g1.next ChessPawnRoomLine.m2 = ChessPawnRoomLine.g2 := ChessGuardedLine.eqGame step2 (by decide) rfl
  change ChessPawnRoomLine.Played (ChessPawnRoomLine.g1.next ChessPawnRoomLine.m2) 7 game
  rw [next2]
  apply ChessPawnRoomLine.Played.move (g := ChessPawnRoomLine.g2) ChessPawnRoomLine.m3 (live (g := ChessPawnRoomLine.g2) (m := ChessPawnRoomLine.m3) (by decide) can2 (by decide) (by decide)) (by decide)
  have next3 : ChessPawnRoomLine.g2.next ChessPawnRoomLine.m3 = ChessPawnRoomLine.g3 := ChessGuardedLine.eqGame step3 (by decide) rfl
  change ChessPawnRoomLine.Played (ChessPawnRoomLine.g2.next ChessPawnRoomLine.m3) 6 game
  rw [next3]
  apply ChessPawnRoomLine.Played.move (g := ChessPawnRoomLine.g3) ChessPawnRoomLine.m4 (live (g := ChessPawnRoomLine.g3) (m := ChessPawnRoomLine.m4) (by decide) can3 (by decide) (by decide)) (by decide)
  have next4 : ChessPawnRoomLine.g3.next ChessPawnRoomLine.m4 = ChessPawnRoomLine.g4 := ChessGuardedLine.eqGame step4 (by decide) rfl
  change ChessPawnRoomLine.Played (ChessPawnRoomLine.g3.next ChessPawnRoomLine.m4) 5 game
  rw [next4]
  apply ChessPawnRoomLine.Played.move (g := ChessPawnRoomLine.g4) ChessPawnRoomLine.m5 (live (g := ChessPawnRoomLine.g4) (m := ChessPawnRoomLine.m5) (by decide) can4 (by decide) (by decide)) (by decide)
  have next5 : ChessPawnRoomLine.g4.next ChessPawnRoomLine.m5 = ChessPawnRoomLine.g5 := ChessGuardedLine.eqGame step5 (by decide) rfl
  change ChessPawnRoomLine.Played (ChessPawnRoomLine.g4.next ChessPawnRoomLine.m5) 4 game
  rw [next5]
  apply ChessPawnRoomLine.Played.move (g := ChessPawnRoomLine.g5) ChessPawnRoomLine.m6 (live (g := ChessPawnRoomLine.g5) (m := ChessPawnRoomLine.m6) (by decide) can5 (by decide) (by decide)) (by decide)
  have next6 : ChessPawnRoomLine.g5.next ChessPawnRoomLine.m6 = ChessPawnRoomLine.g6 := ChessGuardedLine.eqGame step6 (by decide) rfl
  change ChessPawnRoomLine.Played (ChessPawnRoomLine.g5.next ChessPawnRoomLine.m6) 3 game
  rw [next6]
  apply ChessPawnRoomLine.Played.move (g := ChessPawnRoomLine.g6) ChessPawnRoomLine.m7 (live (g := ChessPawnRoomLine.g6) (m := ChessPawnRoomLine.m7) (by decide) can6 (by decide) (by decide)) (by decide)
  have next7 : ChessPawnRoomLine.g6.next ChessPawnRoomLine.m7 = ChessPawnRoomLine.g7 := ChessGuardedLine.eqGame step7 (by decide) rfl
  change ChessPawnRoomLine.Played (ChessPawnRoomLine.g6.next ChessPawnRoomLine.m7) 2 game
  rw [next7]
  apply ChessPawnRoomLine.Played.move (g := ChessPawnRoomLine.g7) ChessPawnRoomLine.m8 (live (g := ChessPawnRoomLine.g7) (m := ChessPawnRoomLine.m8) (by decide) can7 (by decide) (by decide)) (by decide)
  have next8 : ChessPawnRoomLine.g7.next ChessPawnRoomLine.m8 = ChessPawnRoomLine.g8 := ChessGuardedLine.eqGame step8 (by decide) rfl
  change ChessPawnRoomLine.Played (ChessPawnRoomLine.g7.next ChessPawnRoomLine.m8) 1 game
  rw [next8]
  apply ChessPawnRoomLine.Played.move (g := ChessPawnRoomLine.g8) ChessPawnRoomLine.m9 (live (g := ChessPawnRoomLine.g8) (m := ChessPawnRoomLine.m9) (by decide) can8 (by decide) (by decide)) (by decide)
  have next9 : ChessPawnRoomLine.g8.next ChessPawnRoomLine.m9 = ChessPawnRoomLine.g9 := ChessGuardedLine.eqGame step9 (by decide) rfl
  change ChessPawnRoomLine.Played (ChessPawnRoomLine.g8.next ChessPawnRoomLine.m9) 0 game
  rw [next9]
  exact .stop _

#print axioms published_choice_loses
#print axioms real_game
end ChessFifthMoveHistory
