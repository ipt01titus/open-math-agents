import ChessQueenReachable
import ChessQueenTrade
import ChessQueenTradeBlack
import ChessQueenEndgameSearch
namespace ChessQueenControls
open OMA.S_wp_first_move_advantage_in_chess ChessBoundedSearch ChessPrunedSearch ChessQueenEndgameSearch
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

theorem white_prepared : ChessQueenExchangeCheck.prepared .white ChessQueenTrade.position = true := by decide
theorem black_prepared : ChessQueenExchangeCheck.prepared .black ChessQueenTradeBlack.position = true := by decide
theorem initial_uncertified : ChessQueenExchangeCheck.prepared .white initial.pos = false := by decide

private theorem past_trace {g h : Game} {n : Nat} (trace : ChessQueenLine.Played g n h) :
    ChessIrreversible.Past g → ChessIrreversible.Past h := by
  induction trace with
  | stop => exact id
  | move _ _ hm _ ih => exact fun hp => ih (ChessIrreversible.past_next hp hm)

theorem exact_past : ChessIrreversible.Past ChessQueenLine.g92 :=
  past_trace ChessQueenLine.actual_play ChessIrreversible.initial_past

/-- An unbounded guarantee from the recorded 92-ply game, including its history. -/
theorem accepts_all (n : Nat) : evaluate .white n ChessQueenLine.g92 = true := by
  rw [evaluate_eq _ _ _ exact_past, solve_eq, ChessCompactSearch.search_spec _ _ _ exact_past]
  apply necessary .white n
  exact ChessDrawSearch.draw_nonloss (ChessQueenLine.white_draw rfl)

theorem rejects_black : evaluate .black 2 ChessSearchControls.start = false := by
  rw [evaluate_eq _ _ _ (by simp [ChessIrreversible.Past,ChessSearchControls.start])]
  exact ChessSearchControls.rejects_black

#print axioms white_prepared
#print axioms black_prepared
#print axioms accepts_all
#print axioms rejects_black
end ChessQueenControls
