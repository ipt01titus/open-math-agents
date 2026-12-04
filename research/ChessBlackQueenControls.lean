import ChessBlackQueenReachable
import ChessQueenEndgameSearch
namespace ChessBlackQueenControls
open OMA.S_wp_first_move_advantage_in_chess ChessBoundedSearch ChessPrunedSearch ChessQueenEndgameSearch
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

private theorem past_trace {g h : Game} {n : Nat} (trace : ChessBlackQueenLine.Played g n h) :
    ChessIrreversible.Past g → ChessIrreversible.Past h := by
  induction trace with
  | stop => exact id
  | move _ _ hm _ ih => exact fun hp => ih (ChessIrreversible.past_next hp hm)

theorem exact_past : ChessIrreversible.Past ChessBlackQueenLine.g85 :=
  past_trace ChessBlackQueenLine.actual_play ChessIrreversible.initial_past

theorem prepared : ChessQueenExchangeCheck.prepared .black ChessBlackQueenLine.p85 = true := by decide

theorem accepts_all (n : Nat) : evaluate .black n ChessBlackQueenLine.g85 = true := by
  rw [evaluate_eq _ _ _ exact_past, solve_eq, ChessCompactSearch.search_spec _ _ _ exact_past]
  apply necessary .black n
  exact ChessDrawSearch.draw_nonloss (ChessBlackQueenLine.black_draw rfl)

#print axioms prepared
#print axioms accepts_all
end ChessBlackQueenControls
