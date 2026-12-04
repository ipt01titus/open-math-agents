import ChessBlackQueenLine

namespace ChessBlackQueenLine
open OMA.S_wp_first_move_advantage_in_chess
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

def exchange : Move := ⟨(2,2),(1,1),none⟩
def afterExchange := play p85 exchange
def takeKing : Move := ⟨(0,0),(1,1),none⟩
def takeRookA : Move := ⟨(0,1),(1,1),none⟩
def takeRookB : Move := ⟨(1,0),(1,1),none⟩

theorem exchange_legal : Legal p85 exchange := by decide
theorem exchange_check : InCheck afterExchange.board .white := by decide
private theorem response_list : ChessCompactSearch.moves afterExchange = [takeKing,takeRookA,takeRookB] := by rfl
private theorem all_certified : (ChessCompactSearch.moves afterExchange).all
    (fun m => ChessControlledWallCheck.certify .black (play afterExchange m)) = true := by decide

theorem after_draw {g : Game} (pos : g.pos = afterExchange) : ChessBishopRetro.ForcesDraw .black g := by
  apply ChessBishopRetro.opponent_predecessor (by rw [pos]; decide)
    (fun mate => mate.2 ⟨takeKing,by rw [pos]; decide⟩)
  intro m hm
  have yes := List.all_eq_true.mp all_certified m ((ChessCompactSearch.mem_moves _ _).mpr (pos ▸ hm))
  exact ChessControlledWall.draw (ChessControlledWallCheck.certify_sound (by
    change ChessControlledWallCheck.certify .black (play g.pos m) = true
    rw [pos]
    exact yes))

theorem black_draw {g : Game} (pos : g.pos = p85) : ChessBishopRetro.ForcesDraw .black g :=
  ChessBishopRetro.own_predecessor (by rw [pos]; rfl) (by rw [pos]; exact exchange_legal)
    (after_draw (by change play g.pos exchange = _; rw [pos]; rfl))

theorem twenty_six : ChessCaptureHistory.material p85.board = 26 := by decide

theorem reachable_exact_draw :
    ∃ g, Played initial 85 g ∧ ChessCaptureHistory.material g.pos.board = 26 ∧
      Guarantees .black (fun o => o = .draw) g ∧ ¬ Dead g.pos :=
  ⟨g85,actual_play,twenty_six,black_draw rfl,nondead⟩

#print axioms response_list
#print axioms black_draw
#print axioms reachable_exact_draw
end ChessBlackQueenLine
