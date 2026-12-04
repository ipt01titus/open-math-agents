import ChessPawnRoomLine
import ChessReservedObstruction
namespace ChessPawnRoomReachable
open OMA.S_wp_first_move_advantage_in_chess
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

theorem certified : ChessPawnRoomCheck.certify (ChessSparseWalls.shape 6 1) .white ChessPawnRoomLine.p55 = true := by decide

theorem nonloss {g : Game} (pos : g.pos = ChessPawnRoomLine.p55) :
    Guarantees .white (ChessBoundedSearch.nonloss .white) g :=
  ChessPawnRooms.nonloss (ChessPawnRoomCheck.certify_sound (ChessPawnRoomCheck.sparse_inside 6 1 .white)
    (by rw [pos]; exact certified))

theorem material : ChessCaptureHistory.material ChessPawnRoomLine.p55.board = 12 ∧
    ChessPawnBarrierLimits.pawnCount ChessPawnRoomLine.p55.board = 8 := by decide

theorem reachable : ∃ g, ChessPawnRoomLine.Played initial 55 g ∧
    ChessCaptureHistory.material g.pos.board = 12 ∧ ChessPawnBarrierLimits.pawnCount g.pos.board = 8 ∧
    Guarantees .white (ChessBoundedSearch.nonloss .white) g ∧ ¬ Dead g.pos :=
  ⟨ChessPawnRoomLine.g55,ChessPawnRoomLine.actual_play,material.1,material.2,nonloss rfl,ChessPawnRoomLine.nondead⟩

/-- The irreversible early pawn capture permanently excludes every full-chain board. -/
theorem full_chain_impossible_after_capture : ChessReservedObstruction.Out ChessPawnRoomLine.p3 :=
  ChessReservedObstruction.outside .black (by decide)

private theorem past_trace {g h : Game} {n : Nat} (trace : ChessPawnRoomLine.Played g n h) :
    ChessIrreversible.Past g → ChessIrreversible.Past h := by
  induction trace with
  | stop => exact id
  | move _ _ hm _ ih => exact fun hp => ih (ChessIrreversible.past_next hp hm)
theorem actual_past : ChessIrreversible.Past ChessPawnRoomLine.g55 :=
  past_trace ChessPawnRoomLine.actual_play ChessIrreversible.initial_past

#print axioms reachable
#print axioms full_chain_impossible_after_capture
#print axioms actual_past
end ChessPawnRoomReachable
