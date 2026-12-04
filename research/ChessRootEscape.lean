import ChessKnightRestartCases

namespace ChessRootEscape
open OMA.S_wp_first_move_advantage_in_chess ChessBlackOpeningPolicy ChessOpeningReturns
open ChessIrreversible ChessReachableHistory

/-- After any White opening move, even a fixed Black choice (a7-a6)
suffices to prevent the starting position from ever coming back. -/
theorem black_can_prevent {a : Move} (legal : Legal initial.pos a) :
    Legal (play initial.pos a) (answer 0) ∧
    ¬ Reach (play (play initial.pos a) (answer 0)) initial.pos := by
  obtain ⟨i,rfl⟩ := every_opener legal
  exact ⟨(indexed i 0).2,fun reach => (by decide : ¬ 16 ≤ (0 : Fin 20).val)
    ((return_iff i 0).mp reach).2⟩

/-- White can prevent all future returns with a2-a3, independently of
Black's first legal reply. This includes returns arbitrarily far ahead. -/
theorem white_can_prevent : Legal initial.pos (opener 0) ∧
    ∀ b, Legal (first 0) b → ¬ Reach (play (first 0) b) initial.pos := by
  refine ⟨(indexed 0 0).1,?_⟩
  intro b hb
  obtain ⟨j,rfl⟩ := black_complete hb
  exact fun reach => (by decide : ¬ 16 ≤ (0 : Fin 20).val) ((return_iff 0 j).mp reach).1

#print axioms black_can_prevent
#print axioms white_can_prevent
end ChessRootEscape
