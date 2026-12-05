import ChessMasterFriesMate
import ChessMasterFriesGame
import ChessBoundedMateDual

namespace ChessMasterFriesResult
open OMA.S_wp_first_move_advantage_in_chess ChessExecutable ChessMoveDecisions ChessCheckingMate ChessMasterReplay
set_option maxHeartbeats 3200000
set_option maxRecDepth 16384

open ChessIrreversible ChessBoundedSearch ChessMateHorizon ChessMasterFries

private theorem genuine {g h : Game} {n : Nat} (path : ChessPawnRoomLine.Played g n h) (past : Past g) : Past h := by
  induction path with
  | stop => exact past
  | move m _ hm _ ih => exact ih (past_next past hm)

theorem actual_mate : Within 5 g62 := by
  let last : Move := ⟨(5,4),(6,6),none⟩
  let fresh : Game := ⟨ChessMasterFriesMate.b9,0,[]⟩
  have legal : Legal g61.pos last := by decide
  have actual : g61.next last = g62 := ChessGuardedLine.eqGame (ChessSafetyGraph.posEq_sound (by decide)) (by decide) rfl
  have agreed := ChessCompactSearch.next_agrees (genuine reached61 initial_past) legal
  have reset : (g61.next last).clock = 0 := by decide
  have eq : ChessCompactSearch.next g61 last = fresh := by
    rw [ChessCompactSearch.next,if_pos reset,actual]
    rfl
  rw [actual,eq] at agreed
  have prior : ChessClockBounded.Prior .black 6 fresh := by intro q h; cases h
  have bad : ¬ Held .black 6 fresh := ChessClockBounded.defeats (g := fresh) (ChessMasterFriesMate.m9 0 (by decide)) prior (by decide)
  exact ChessBoundedMateDual.within 5 (fun h => bad ((ChessCompactSearch.agrees_held agreed .black _).mp h))
theorem wins : Guarantees .white (fun o => o = .whiteWins) g62 := actual_mate.wins
#print axioms wins
end ChessMasterFriesResult
