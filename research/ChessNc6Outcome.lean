import ChessBoundedMateDual
import ChessE5RestartCut
import ChessNc6Positions

namespace ChessNc6Outcome
open OMA.S_wp_first_move_advantage_in_chess ChessE5Line ChessCheckingMate ChessMateHorizon
open ChessIrreversible ChessMoveDecisions ChessExecutable ChessMateDag
open ChessBoundedSearch ChessE5RestartCut
set_option maxHeartbeats 3200000
set_option maxRecDepth 16384
abbrev nc6 := ChessE5Rook.reply_b8c6
def takeC7 : Move := ⟨(1,6),(2,6),none⟩
abbrev branch := g13.next nc6
abbrev capture := branch.next takeC7

private theorem genuine {g h : Game} {n : Nat} (path : ChessPawnRoomLine.Played g n h)
    (past : Past g) : Past h := by
  induction path with
  | stop => exact past
  | move m _ hm _ ih => exact ih (past_next past hm)

theorem prior13 : Past g13 := by
  have a : Past g9 := genuine ChessFifthMoveFrontier.real_game initial_past
  have b := next10 ▸ past_next a legal10
  have d := next11 ▸ past_next b legal11
  have e := next12 ▸ past_next d legal12
  exact next13 ▸ past_next e legal13

theorem win_of_tree (tree : Good 18 ChessNc6Mate.p2364) : Within 19 branch := by
  have nc : Legal p13 nc6 := by decide
  have take : Legal branch.pos takeC7 := by decide
  have board : capture.pos = ChessNc6Mate.p2364 := ChessSafetyGraph.posEq_sound (by decide)
  have reset : capture.clock = 0 := by decide
  obtain ⟨live,_,_⟩ := ChessE5Rook.free_rook nc6 nc
  apply Within.own takeC7 live rfl take
  apply ChessBoundedMateDual.within 18
  let fresh : Game := ⟨ChessNc6Mate.p2364,0,[]⟩
  have valid : ChessClockBounded.Prior .black 19 fresh := by
    intro q mem
    cases mem
  have losing : ¬ Held .black 19 fresh :=
    ChessClockBounded.defeats (g := fresh) (tree 0 (by decide)) valid (by decide)
  have ag := ChessCompactSearch.next_agrees (past_next prior13 nc) take
  have nxt : ChessCompactSearch.next branch takeC7 = fresh := by
    rw [ChessCompactSearch.next,if_pos reset]
    change Game.mk capture.pos capture.clock [] = Game.mk ChessNc6Mate.p2364 0 []
    rw [board,reset]
  rw [nxt] at ag
  exact fun h => losing ((ChessCompactSearch.agrees_held ag .black 19).mp h)

#print axioms win_of_tree
end ChessNc6Outcome
