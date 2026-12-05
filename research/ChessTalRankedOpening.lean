import ChessRankedCache
import ChessTalF8Data

namespace ChessTalRankedOpening
open OMA.S_wp_first_move_advantage_in_chess ChessTacticalSearch
def oracle := ChessRankedCache.audited ChessTalF8.table ChessTalF8.size
theorem root : (type_of% @OMA.S_wp_first_move_advantage_in_chess.main) ↔
    (search oracle .white 21751 initial [] && search oracle .black 21751 initial []) = true :=
  exact_root (ChessRankedCache.auditedCertified _ _)
#print axioms root
end ChessTalRankedOpening
