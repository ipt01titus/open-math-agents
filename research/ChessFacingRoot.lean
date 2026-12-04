import ChessClaimRoot
import ChessFacingBudget

/-! The exact finite cuts and the rank certificate for the proposed three-way reduction. -/
namespace ChessFacingRoot
open OMA.S_wp_first_move_advantage_in_chess ChessBoundedSearch
open ChessClaimHorizon ChessClaimRoot ChessKingsPersist ChessCaptureHistory

def resources : ResetBudget :=
  fromMaterialBound ChessFacingBudget.budget ChessFacingBudget.material_le_budget
    ChessFacingBudget.budget_le ChessFacingBudget.reset_strict

theorem initial_horizon (c : Color) : horizon resources c initial = 11800 := by
  change 100 * (ChessFacingBudget.budget initial.pos - 3).toNat + countdown c .white 0 = _
  rw [ChessFacingBudget.budget_initial]
  cases c <;> decide

theorem reduced_root : (type_of% @OMA.S_wp_first_move_advantage_in_chess.main) ↔
    Held .white 11801 initial ∧ Held .black 11800 initial :=
  exact_at_root (r := resources) initial_valid 5900 (initial_horizon _) (initial_horizon _)

theorem exact_search : (type_of% @OMA.S_wp_first_move_advantage_in_chess.main) ↔
    (ChessPawnRoomEndgameSearch.evaluate .white 11801 initial &&
     ChessPawnRoomEndgameSearch.evaluate .black 11800 initial) = true :=
  search_at_root _ _ reduced_root

/-- An independent numerical certificate. The finite-strategy obligations refer only to the rules. -/
theorem rank_certificate :
    ∃ D : Position → Prop, ∃ rank : Color → Game → ℕ,
      D initial.pos ∧ (∀ c, rank c initial ≤ 11800) ∧
      ∀ c g m, D g.pos → Legal g.pos m → D (g.next m).pos ∧
        (¬ Dead (g.next m).pos → (g.pos.turn = c → ¬ CanClaimDraw g) →
          rank c (g.next m) < rank c g) := by
  refine ⟨Valid, horizon resources, initial_valid, fun c => (initial_horizon c).le, ?_⟩
  intro c g m valid legal
  have nextValid := next_valid valid legal
  refine ⟨nextValid, fun live pass => decreases resources (c := c) valid legal ?_ pass⟩
  intro few
  exact live (dead_of_material_le_two nextValid few)

#print axioms reduced_root
#print axioms exact_search
#print axioms rank_certificate
end ChessFacingRoot
