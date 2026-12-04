import ChessBranchClosure
import ChessThresholdRoot
import ChessCachedSearch

/-! The solved middlegame positions instantiate the new threshold certificate
and can be used as unconditional safe cutoffs in the original root search. -/
namespace ChessBranchThresholds
open OMA.S_wp_first_move_advantage_in_chess ChessThresholdRoot ChessClockThreshold
open ChessSafetyGraph ChessPawnRoomLine ChessBranchClosure ChessClockAttack

theorem before_a4_zero : lower .white p50 = 0 := by
  have no := (ChessClockRoot.fresh .white p50 0).mp (before_a4 _ rfl)
  have := (lower_spec (by decide : 0 ≤ 150)).mpr no
  omega

theorem after_a4_zero : lower .white p51 = 0 := by
  have no := (ChessClockRoot.fresh .white p51 0).mp (after_a4 _ rfl)
  have := (lower_spec (by decide : 0 ≤ 150)).mpr no
  omega

def cache : ChessCachedSearch.Cache where
  hit := fun c p => decide (c = .white) && (posEq p p50 || posEq p p51)
  sound := by
    intro c p hit
    obtain ⟨col,branch⟩ := Bool.and_eq_true_iff.mp hit
    obtain rfl := of_decide_eq_true col
    rcases Bool.or_eq_true_iff.mp branch with l | r
    · exact before_a4 _ (posEq_sound l)
    · exact after_a4 _ (posEq_sound r)

theorem root_with_cutoffs : (type_of% @OMA.S_wp_first_move_advantage_in_chess.main) ↔
    (ChessCachedSearch.evaluate cache .white 11801 initial && ChessCachedSearch.evaluate cache .black 11800 initial) = true :=
  ChessCachedSearch.exact_root cache

#print axioms before_a4_zero
#print axioms after_a4_zero
#print axioms root_with_cutoffs
end ChessBranchThresholds
