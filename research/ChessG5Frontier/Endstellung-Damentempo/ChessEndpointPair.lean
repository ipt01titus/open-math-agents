import ChessEndpointTempo
namespace ChessEndpointPair
open OMA.S_wp_first_move_advantage_in_chess ChessRankSwap ChessPawnRepairs ChessRestart ChessEndpointTempo ChessSparseCandidates

/-- Two legal two-ply positions on either end of a verified tempo relation cannot both be Black wins. -/
theorem white_pair {g : Game} {s v : Move} {r : Route} (t : g.pos.turn = .white)
    (checked : works g s r = true) (lv : Legal (g.next s).pos v) :
    Safe .white ((g.next s).next v) ∨ Safe .white (direct g (mv v) r) := by
  classical
  by_cases sw : Safe .white (direct g (mv v) r)
  · exact .inr sw
  have blackWin := (@ChessOutcomeDuality.win_iff .white (direct g (mv v) r)).mpr sw
  have sb : Safe .black (direct g (mv v) r) := ChessDrawSearch.goal_mono blackWin (by intro o ho; change o = .blackWins at ho; subst o; intro h; cases h)
  have a := (allLegal_spec ..).mp (Bool.and_eq_true_iff.mp checked).2 v lv
  have link_ok : link g s v r = true := by simpa [lv] using a
  obtain ⟨facts,same⟩ := Bool.and_eq_true_iff.mp link_ok
  obtain ⟨_,lf,distinct,clock⟩ := of_decide_eq_true facts
  apply Or.inl
  apply pick (m := r.finish) (by change g.pos.turn.other.other = .white; rw [t]; rfl) lf
  have fresh := (ChessSingleVisits.forget .black _ (ChessSingleVisits.of_distinct _ distinct)).mp sb
  exact ChessHistoryDominanceOrder.from_fresh (ChessFrontierSame.sound same) clock .white
    ((ChessRankSwap.freshSwap .black _ _).mpr fresh)
#print axioms white_pair
end ChessEndpointPair
