import ChessReserveLine
import ChessBlackReserveLine
namespace ChessReservedReachable
open OMA.S_wp_first_move_advantage_in_chess
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

theorem white_certified : ChessReservedWallCheck.certify .white ChessReserveLine.p47 = true := by decide
theorem black_certified : ChessReservedWallCheck.certify .black ChessBlackReserveLine.p49 = true := by decide

theorem white_draw {g : Game} (pos : g.pos = ChessReserveLine.p47) :
    Guarantees .white (fun o => o = .draw) g :=
  ChessReservedWall.draw (ChessReservedWallCheck.certify_sound (by rw [pos]; exact white_certified))
theorem black_draw {g : Game} (pos : g.pos = ChessBlackReserveLine.p49) :
    Guarantees .black (fun o => o = .draw) g :=
  ChessReservedWall.draw (ChessReservedWallCheck.certify_sound (by rw [pos]; exact black_certified))

theorem white_material : ChessCaptureHistory.material ChessReserveLine.p47.board = 28 ∧
    ChessReservedExamples.friendlyCount .white ChessReserveLine.p47.board = 16 := by decide
theorem black_material : ChessCaptureHistory.material ChessBlackReserveLine.p49.board = 28 ∧
    ChessReservedExamples.friendlyCount .black ChessBlackReserveLine.p49.board = 16 := by decide

theorem white_reachable : ∃ g, ChessReserveLine.Played initial 47 g ∧
    ChessCaptureHistory.material g.pos.board = 28 ∧ ChessReservedExamples.friendlyCount .white g.pos.board = 16 ∧
    Guarantees .white (fun o => o = .draw) g ∧ ¬ Dead g.pos :=
  ⟨ChessReserveLine.g47,ChessReserveLine.actual_play,white_material.1,white_material.2,
    white_draw rfl,ChessReserveLine.nondead⟩
theorem black_reachable : ∃ g, ChessBlackReserveLine.Played initial 49 g ∧
    ChessCaptureHistory.material g.pos.board = 28 ∧ ChessReservedExamples.friendlyCount .black g.pos.board = 16 ∧
    Guarantees .black (fun o => o = .draw) g ∧ ¬ Dead g.pos :=
  ⟨ChessBlackReserveLine.g49,ChessBlackReserveLine.actual_play,black_material.1,black_material.2,
    black_draw rfl,ChessBlackReserveLine.nondead⟩

private theorem past_white {g h : Game} {n : Nat} (trace : ChessReserveLine.Played g n h) :
    ChessIrreversible.Past g → ChessIrreversible.Past h := by
  induction trace with
  | stop => exact id
  | move _ _ hm _ ih => exact fun hp => ih (ChessIrreversible.past_next hp hm)
private theorem past_black {g h : Game} {n : Nat} (trace : ChessBlackReserveLine.Played g n h) :
    ChessIrreversible.Past g → ChessIrreversible.Past h := by
  induction trace with
  | stop => exact id
  | move _ _ hm _ ih => exact fun hp => ih (ChessIrreversible.past_next hp hm)

theorem white_past : ChessIrreversible.Past ChessReserveLine.g47 :=
  past_white ChessReserveLine.actual_play ChessIrreversible.initial_past
theorem black_past : ChessIrreversible.Past ChessBlackReserveLine.g49 :=
  past_black ChessBlackReserveLine.actual_play ChessIrreversible.initial_past

#print axioms white_reachable
#print axioms black_reachable
#print axioms white_past
#print axioms black_past
end ChessReservedReachable
