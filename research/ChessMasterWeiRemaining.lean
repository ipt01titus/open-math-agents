import ChessMasterHistoryTrap
import ChessMasterWeiA6
import ChessMasterWeiD6
import ChessMasterWeiF1
import ChessMasterWeiF3
import ChessMasterWeiF5
import ChessMasterWeiG3
import ChessMasterWeiG6
import ChessMasterWeiH7

namespace ChessMasterWeiRemaining
open OMA.S_wp_first_move_advantage_in_chess ChessExecutable ChessMoveDecisions ChessCheckingMate ChessMasterReplay ChessPawnRoomLine
set_option maxHeartbeats 3200000
set_option maxRecDepth 16384

open ChessMasterWei ChessMasterHistoryTrap ChessRestart ChessHistoryDominance ChessBareKing
def remaining19 : List Move := [⟨(3,2),(1,0),none⟩, ⟨(3,2),(3,0),none⟩, ⟨(3,2),(2,1),none⟩, ⟨(3,2),(3,1),none⟩, ⟨(3,2),(4,1),none⟩, ⟨(3,2),(0,2),none⟩, ⟨(3,2),(1,2),none⟩, ⟨(3,2),(4,2),none⟩, ⟨(3,2),(7,2),none⟩, ⟨(3,2),(2,3),none⟩, ⟨(3,2),(4,3),none⟩, ⟨(3,2),(1,4),none⟩, ⟨(3,2),(3,4),none⟩, ⟨(3,2),(3,6),none⟩, ⟨(3,2),(3,7),none⟩, ⟨(6,3),(7,2),none⟩, ⟨(6,3),(7,3),none⟩, ⟨(6,3),(6,4),none⟩, ⟨(6,3),(7,4),none⟩]
theorem count : remaining19.length = 19 ∧ remaining19.Nodup := by decide

theorem draw_if_19 (other : ∀ m ∈ remaining19, Safe .black (fresh (play g216.pos m))) :
    Safe .white g216 ∧ Safe .black g216 := by
  apply conditional_draw
  intro m inside
  have legal : Legal g216.pos m := by
    have test : remainder.all (fun r => decide (Legal g216.pos r)) = true := by decide
    exact of_decide_eq_true (List.all_eq_true.mp test m inside)
  have cut : m ∈ ⟨(3,2),(0,5),none⟩ :: ⟨(3,2),(3,5),none⟩ :: ⟨(3,2),(5,0),none⟩ :: ⟨(3,2),(5,2),none⟩ :: ⟨(3,2),(5,4),none⟩ :: ⟨(3,2),(6,2),none⟩ :: ⟨(3,2),(6,5),none⟩ :: ⟨(3,2),(7,6),none⟩ :: remaining19 := by
    have test : remainder.all (fun r => decide (r ∈ ⟨(3,2),(0,5),none⟩ :: ⟨(3,2),(3,5),none⟩ :: ⟨(3,2),(5,0),none⟩ :: ⟨(3,2),(5,2),none⟩ :: ⟨(3,2),(5,4),none⟩ :: ⟨(3,2),(6,2),none⟩ :: ⟨(3,2),(6,5),none⟩ :: ⟨(3,2),(7,6),none⟩ :: remaining19)) = true := by decide
    exact of_decide_eq_true (List.all_eq_true.mp test m inside)
  simp only [List.mem_cons] at cut
  rcases cut with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rest
  · exact ChessMasterWeiA6.block _ rfl (last_safe_next legal)
  · exact ChessMasterWeiD6.block _ rfl (last_safe_next legal)
  · exact ChessMasterWeiF1.block _ rfl (last_safe_next legal)
  · exact ChessMasterWeiF3.block _ rfl (last_safe_next legal)
  · exact ChessMasterWeiF5.block _ rfl (last_safe_next legal)
  · exact ChessMasterWeiG3.block _ rfl (last_safe_next legal)
  · exact ChessMasterWeiG6.block _ rfl (last_safe_next legal)
  · exact ChessMasterWeiH7.block _ rfl (last_safe_next legal)
  · exact other m rest
#print axioms draw_if_19
end ChessMasterWeiRemaining
