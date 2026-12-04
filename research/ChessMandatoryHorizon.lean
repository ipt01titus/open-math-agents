import ChessFacingBudget

/-! A legal game has a finite length even if neither player makes a draw claim. -/
namespace ChessMandatoryHorizon
open OMA.S_wp_first_move_advantage_in_chess ChessKingsPersist
open ChessFiniteHorizon (Prefix)

/-- When only the kings remain no further move in a live game is possible. -/
def horizon (g : Game) : ℕ :=
  if ChessFacingBudget.budget g.pos ≤ 2 then 0
  else 150 * (ChessFacingBudget.budget g.pos - 3).toNat + (150 - g.clock)

theorem decreases {g : Game} (v : Valid g.pos) (live : ∀ o, ¬ Ended g o)
    {m : Move} (hm : Legal g.pos m) : horizon (g.next m) < horizon g := by
  have nmate : ¬ Checkmate g.pos := fun h => live _ (Or.inl ⟨h,rfl⟩)
  have hc : g.clock < 150 := by
    by_contra! h
    exact live .draw (Or.inr ⟨nmate,rfl,Or.inr (Or.inr (Or.inr h))⟩)
  have pos : ¬ ChessFacingBudget.budget g.pos ≤ 2 := by
    intro low
    have d := dead_of_material_le_two v ((ChessFacingBudget.material_le_budget g.pos).trans low)
    exact live .draw (Or.inr ⟨nmate,rfl,Or.inr (Or.inl d)⟩)
  rw [horizon, horizon, if_neg pos]
  change (if ChessFacingBudget.budget (play g.pos m) ≤ 2 then 0 else
    150 * (ChessFacingBudget.budget (play g.pos m) - 3).toNat + (150 - (g.next m).clock)) < _
  split
  · omega
  · rename_i high
    have weak := ChessFacingBudget.budget_le v hm
    simp only [Game.next]
    split
    · rename_i reset
      have strict := ChessFacingBudget.reset_strict v hm reset
      omega
    · omega

theorem bound {g : Game} {n : ℕ} (v : Valid g.pos) (path : Prefix g n) : n ≤ horizon g := by
  induction path with
  | stop => exact Nat.zero_le _
  | step _ live hm _ ih =>
    have child := ih (next_valid v hm)
    have smaller := decreases v live hm
    omega

theorem horizon_initial : horizon initial = 17700 := by
  simp [horizon, ChessFacingBudget.budget_initial, show initial.clock = 0 from rfl]

/-- Every live-play prefix from the standard starting position lasts at most
17,700 plies, regardless of optional claims and player choices. -/
theorem initial_bound {n : ℕ} (path : Prefix initial n) : n ≤ 17700 :=
  horizon_initial ▸ bound initial_valid path

#print axioms decreases
#print axioms initial_bound
end ChessMandatoryHorizon
