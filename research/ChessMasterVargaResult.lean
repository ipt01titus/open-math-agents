import ChessMasterVargaMate
import ChessMasterVargaGame
import ChessBoundedMateDual

namespace ChessMasterVargaResult
open OMA.S_wp_first_move_advantage_in_chess ChessExecutable ChessMoveDecisions ChessCheckingMate ChessMasterReplay
set_option maxHeartbeats 3200000
set_option maxRecDepth 16384

open ChessIrreversible ChessBoundedSearch ChessMateHorizon ChessMasterVarga

private theorem genuine {g h : Game} {n : Nat} (path : ChessPawnRoomLine.Played g n h) (past : Past g) : Past h := by
  induction path with
  | stop => exact past
  | move m _ hm _ ih => exact ih (past_next past hm)

theorem actual_mate : Within 13 g96 := by
  let last : Move := ⟨(0,4),(0,3),none⟩
  let fresh : Game := ⟨ChessMasterVargaMate.b76,0,[]⟩
  have legal : Legal g95.pos last := by decide
  have actual : g95.next last = g96 := ChessGuardedLine.eqGame (ChessSafetyGraph.posEq_sound (by decide)) (by decide) rfl
  have agreed := ChessCompactSearch.next_agrees (genuine reached95 initial_past) legal
  have reset : (g95.next last).clock = 0 := by decide
  have eq : ChessCompactSearch.next g95 last = fresh := by
    rw [ChessCompactSearch.next,if_pos reset,actual]
    rfl
  rw [actual,eq] at agreed
  have prior : ChessClockBounded.Prior .black 14 fresh := by intro q h; cases h
  have bad : ¬ Held .black 14 fresh := ChessClockBounded.defeats (g := fresh) (ChessMasterVargaMate.m76 0 (by decide)) prior (by decide)
  exact ChessBoundedMateDual.within 13 (fun h => bad ((ChessCompactSearch.agrees_held agreed .black _).mp h))
theorem wins : Guarantees .white (fun o => o = .whiteWins) g96 := actual_mate.wins
#print axioms wins
end ChessMasterVargaResult
