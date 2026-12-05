import ChessMasterGrischukGame
import ChessMasterBlackMate
import ChessClockBounded
import ChessMasterGrischukTree

namespace ChessMasterGrischukResult
open OMA.S_wp_first_move_advantage_in_chess ChessMasterGrischuk ChessMasterBlackMate
open ChessIrreversible ChessBoundedSearch ChessExecutable ChessMoveDecisions ChessCheckingMate
set_option maxHeartbeats 3200000
set_option maxRecDepth 16384
private theorem genuine {g h : Game} {n : Nat} (path : ChessPawnRoomLine.Played g n h) (past : Past g) : Past h := by
  induction path with
  | stop => exact past
  | move m _ hm _ ih => exact ih (past_next past hm)
def take : Move := ⟨(1,2),(2,1),none⟩
theorem board : g61.next take = g62 := ChessGuardedLine.eqGame (ChessSafetyGraph.posEq_sound (by decide)) (by decide) rfl

theorem winning : BlackWithin 7 g61 := by
  have legal : Legal g61.pos take := by decide
  let fresh : Game := ⟨p62,0,[]⟩
  have agreed := ChessCompactSearch.next_agrees (genuine reached61 initial_past) legal
  have reset : (g61.next take).clock = 0 := by decide
  have eq : ChessCompactSearch.next g61 take = fresh := by rw [ChessCompactSearch.next,if_pos reset,board]; rfl
  rw [board,eq] at agreed
  have prior : ChessClockBounded.Prior .white 7 fresh := by intro q h; cases h
  have bad : ¬ Held .white 7 fresh := ChessClockBounded.defeats (g := fresh) ChessMasterGrischukTree.tree prior (by decide)
  have tail := within 6 (fun h => bad ((ChessCompactSearch.agrees_held agreed .white _).mp h))
  have live : ∀ o, ¬ Ended g61 o := by
    apply ChessGuardedLine.live_of (g := g61) legal (fun hd => hd can61)
    · apply ChessMasterReplay.no_five (a := (1,2)) (b := (6,0))
      decide +kernel
    · decide
  exact BlackWithin.own take live rfl legal (board ▸ tail)
#print axioms winning
end ChessMasterGrischukResult
