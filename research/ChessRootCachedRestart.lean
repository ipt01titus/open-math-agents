import ChessRestartSearch
import ChessCachedSearch

namespace ChessRootCachedRestart
open OMA.S_wp_first_move_advantage_in_chess ChessRestart ChessRootRestarts
open ChessRestartSearch ChessCachedSearch ChessIrreversible

def atFrontier (cache : Cache) (c : Color) (g : Game) :=
  ChessSafetyGraph.posEq g.pos initial.pos || cache.hit c g.pos ||
  evaluate cache c (ChessFiniteHorizon.horizon g + 1) g

theorem sufficient (cache : Cache) (c : Color)
    (passed : prefixTest c (atFrontier cache c) 4 initial = true) : Safe c initial := by
  apply (exact_four c).mpr
  apply soundPrefix (leaf := atFrontier cache c) _ (fun _ h => .inl h) _ initial_past passed
  intro z past yes
  rcases Bool.or_eq_true_iff.mp yes with first | solved
  · rcases Bool.or_eq_true_iff.mp first with same | known
    · exact .inr (ChessSafetyGraph.posEq_sound same)
    · exact .inl ((ChessHistoryDominance.dominates_fresh z).nonloss c (cache.sound c z.pos known))
  · apply Or.inl
    apply (full_iff past).mp
    rw [evaluate_eq cache c _ z past] at solved
    exact solved

theorem both (cache : Cache)
    (passed : (prefixTest .white (atFrontier cache .white) 4 initial &&
      prefixTest .black (atFrontier cache .black) 4 initial) = true) :
    type_of% @OMA.S_wp_first_move_advantage_in_chess.main :=
  ⟨sufficient cache .white (Bool.and_eq_true_iff.mp passed).1,
   sufficient cache .black (Bool.and_eq_true_iff.mp passed).2⟩

#print axioms both
end ChessRootCachedRestart
