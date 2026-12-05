import ChessPawnTempoC
import ChessFrontierExact
import ChessC5Case0
import ChessC5Case1
import ChessC5Case2
import ChessC5Case3
import ChessC5Case4
import ChessC5Case5
import ChessC5Case6
import ChessC5Case7
import ChessC5Case8
import ChessC5Case9
import ChessC5Case10
import ChessC5Case11
import ChessC5Case12
import ChessC5Case13
import ChessC5Case14
import ChessC5Case15
import ChessC5Case16
import ChessC5Case17
import ChessC5Case18
import ChessC5Case19
namespace ChessC5Root
open ChessOpeningFrontier ChessFrontierBranches ChessC5Data OMA.S_wp_first_move_advantage_in_chess
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
theorem sufficient (rest : Obligations .black pending) : type_of% @OMA.S_wp_first_move_advantage_in_chess.main := by
  apply ChessPawnTempoC.sufficient
  apply start (rows := ChessPawnTempoC.rows) _ rest
  intro r hr
  change r ∈ [ChessC5Case0.row,ChessC5Case1.row,ChessC5Case2.row,ChessC5Case3.row,ChessC5Case4.row,ChessC5Case5.row,ChessC5Case6.row,ChessC5Case7.row,ChessC5Case8.row,ChessC5Case9.row,ChessC5Case10.row,ChessC5Case11.row,ChessC5Case12.row,ChessC5Case13.row,ChessC5Case14.row,ChessC5Case15.row,ChessC5Case16.row,ChessC5Case17.row,ChessC5Case18.row,ChessC5Case19.row] at hr
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ChessC5Case0.supported
  · exact ChessC5Case1.supported
  · exact ChessC5Case2.supported
  · exact ChessC5Case3.supported
  · exact ChessC5Case4.supported
  · exact ChessC5Case5.supported
  · exact ChessC5Case6.supported
  · exact ChessC5Case7.supported
  · exact ChessC5Case8.supported
  · exact ChessC5Case9.supported
  · exact ChessC5Case10.supported
  · exact ChessC5Case11.supported
  · exact ChessC5Case12.supported
  · exact ChessC5Case13.supported
  · exact ChessC5Case14.supported
  · exact ChessC5Case15.supported
  · exact ChessC5Case16.supported
  · exact ChessC5Case17.supported
  · exact ChessC5Case18.supported
  · exact ChessC5Case19.supported
theorem of_computation (h : ChessFrontierExact.allSafe .black pending 269 = true) : type_of% @OMA.S_wp_first_move_advantage_in_chess.main :=
  sufficient (ChessFrontierExact.fromAll outside h)
#print axioms sufficient
#print axioms of_computation
end ChessC5Root
