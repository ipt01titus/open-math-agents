import ChessQueenLine

namespace ChessQueenLine
open OMA.S_wp_first_move_advantage_in_chess
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

def exchange : Move := ⟨(2,5),(1,6),none⟩
def afterExchange := play p92 exchange
def takeKing : Move := ⟨(0,7),(1,6),none⟩
def takeRookA : Move := ⟨(0,6),(1,6),none⟩
def takeRookB : Move := ⟨(1,7),(1,6),none⟩

theorem exchange_legal : Legal p92 exchange := by decide
theorem exchange_check : InCheck afterExchange.board .black := by decide
private theorem response_list : ChessCompactSearch.moves afterExchange = [takeRookA,takeKing,takeRookB] := by rfl
private theorem all_certified : (ChessCompactSearch.moves afterExchange).all
    (fun m => ChessControlledWallCheck.certify .white (play afterExchange m)) = true := by decide

theorem after_draw {g : Game} (pos : g.pos = afterExchange) : ChessBishopRetro.ForcesDraw .white g := by
  apply ChessBishopRetro.opponent_predecessor (by rw [pos]; decide)
    (fun mate => mate.2 ⟨takeKing,by rw [pos]; decide⟩)
  intro m hm
  have yes := List.all_eq_true.mp all_certified m ((ChessCompactSearch.mem_moves _ _).mpr (pos ▸ hm))
  exact ChessControlledWall.draw (ChessControlledWallCheck.certify_sound (by
    change ChessControlledWallCheck.certify .white (play g.pos m) = true
    rw [pos]
    exact yes))

theorem white_draw {g : Game} (pos : g.pos = p92) : ChessBishopRetro.ForcesDraw .white g :=
  ChessBishopRetro.own_predecessor (by rw [pos]; rfl) (by rw [pos]; exact exchange_legal)
    (after_draw (by change play g.pos exchange = _; rw [pos]; rfl))

theorem twenty_six : ChessCaptureHistory.material p92.board = 26 := by decide

theorem reachable_exact_draw :
    ∃ g, Played initial 92 g ∧ ChessCaptureHistory.material g.pos.board = 26 ∧
      Guarantees .white (fun o => o = .draw) g ∧ ¬ Dead g.pos :=
  ⟨g92,actual_play,twenty_six,white_draw rfl,nondead⟩

#print axioms response_list
#print axioms white_draw
#print axioms reachable_exact_draw
end ChessQueenLine
