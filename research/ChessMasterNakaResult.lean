import ChessMasterNakaMate
import ChessMasterNakaGame
import ChessBoundedMateDual

namespace ChessMasterNakaResult
open OMA.S_wp_first_move_advantage_in_chess ChessExecutable ChessMoveDecisions ChessCheckingMate ChessMasterReplay
set_option maxHeartbeats 3200000
set_option maxRecDepth 16384

open ChessIrreversible ChessBoundedSearch ChessMateHorizon ChessMasterNaka

private theorem genuine {g h : Game} {n : Nat} (path : ChessPawnRoomLine.Played g n h) (past : Past g) : Past h := by
  induction path with
  | stop => exact past
  | move m _ hm _ ih => exact ih (past_next past hm)

theorem actual_mate : Within 15 g30 := by
  let last : Move := ⟨(5,6),(4,5),none⟩
  let fresh : Game := ⟨ChessMasterNakaMate.b83,0,[]⟩
  have legal : Legal g29.pos last := by decide
  have actual : g29.next last = g30 := ChessGuardedLine.eqGame (ChessSafetyGraph.posEq_sound (by decide)) (by decide) rfl
  have agreed := ChessCompactSearch.next_agrees (genuine reached29 initial_past) legal
  have reset : (g29.next last).clock = 0 := by decide
  have eq : ChessCompactSearch.next g29 last = fresh := by
    rw [ChessCompactSearch.next,if_pos reset,actual]
    rfl
  rw [actual,eq] at agreed
  have prior : ChessClockBounded.Prior .black 16 fresh := by intro q h; cases h
  have bad : ¬ Held .black 16 fresh := ChessClockBounded.defeats (g := fresh) (ChessMasterNakaMate.m83 0 (by decide)) prior (by decide)
  exact ChessBoundedMateDual.within 15 (fun h => bad ((ChessCompactSearch.agrees_held agreed .black _).mp h))
theorem wins : Guarantees .white (fun o => o = .whiteWins) g30 := actual_mate.wins
#print axioms wins
end ChessMasterNakaResult
