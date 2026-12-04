import ChessControlledWallCheck
import ChessRookCounter
namespace ChessControlledWallExamples
open OMA.S_wp_first_move_advantage_in_chess ChessControlledWall
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

theorem white_region : Region .white ChessRookCounter.g57 := ChessControlledWallCheck.certify_sound (by decide)
theorem black_region : Region .black ChessRookCounter.g57 := ChessControlledWallCheck.certify_sound (by decide)

theorem reachable_bilateral :
    (∃ g, ChessRookCounter.Played initial 57 g ∧
      ChessCaptureHistory.material g.pos.board = 24 ∧
      Guarantees .white (fun o => o ≠ .blackWins) g ∧
      Guarantees .black (fun o => o ≠ .whiteWins) g ∧ ¬ Dead g.pos) :=
  ⟨ChessRookCounter.g57,ChessRookCounter.actual_play,ChessRookCounter.twenty_four,
    nonloss white_region,nonloss black_region,ChessRookCounter.rook_wall_can_mate⟩

#print axioms reachable_bilateral
theorem reachable_exact_draw :
    ∃ g, ChessRookCounter.Played initial 57 g ∧
      ChessCaptureHistory.material g.pos.board = 24 ∧
      Guarantees .white (fun o => o = .draw) g ∧ Guarantees .black (fun o => o = .draw) g ∧ ¬ Dead g.pos :=
  ⟨ChessRookCounter.g57,ChessRookCounter.actual_play,ChessRookCounter.twenty_four,
    draw white_region,draw black_region,ChessRookCounter.rook_wall_can_mate⟩

#print axioms reachable_exact_draw
end ChessControlledWallExamples
