import ChessClaimHorizon
import ChessResourceBudget
import ChessKingsPersist
import ChessPawnRoomEndgameSearch

/-! Exact non-loss search cutoffs for the official root, retaining the certified endgame leaves. -/
namespace ChessClaimRoot
open OMA.S_wp_first_move_advantage_in_chess ChessBoundedSearch
open ChessClaimHorizon ChessKingsPersist ChessCaptureHistory

/-- Only legal positions with at most two occupied squares are cut off here. -/
theorem exhausted (c : Color) (g : Game) (v : Valid g.pos) (few : material g.pos.board ≤ 2) :
    Guarantees c (nonloss c) g := by
  have dead := dead_of_material_le_two v few
  apply Guarantees.ended (o := .draw)
  · exact .inr ⟨fun mat => dead ⟨_, .refl, mat⟩, rfl, .inr (.inl dead)⟩
  · cases c <;> simp [nonloss, winOf, Color.other]

/-- At every continuing destination, two kings and at least one other piece are present. -/
def fromMaterialBound (value : Position → ℤ)
    (floorBound : ∀ p, material p.board ≤ value p)
    (mono : ∀ {p m}, Valid p → Legal p m → value (play p m) ≤ value p)
    (strict : ∀ {p m}, Valid p → Legal p m →
      (p.board m.src = some ⟨p.turn,.pawn⟩ ∨ p.board m.dst ≠ none) →
      value (play p m) < value p) : ResetBudget where
  domain := Valid
  cutoff := fun p => material p.board ≤ 2
  certified := exhausted
  value := fun p => (value p - 3).toNat
  next_mem := next_valid
  mono := by
    intro p m v hm _
    have := mono v hm
    omega
  strict := by
    intro p m v hm uncut reset
    have := strict v hm reset
    have := floorBound (play p m)
    omega

def resources : ResetBudget :=
  fromMaterialBound ChessResourceBudget.budget ChessResourceBudget.material_le_budget
    (fun _ hm => ChessResourceBudget.budget_le hm)
    (fun _ hm => ChessResourceBudget.reset_strict hm)

theorem initial_horizon (c : Color) : horizon resources c initial = 12600 := by
  change 100 * (ChessResourceBudget.budget initial.pos - 3).toNat + countdown c .white 0 = _
  rw [ChessResourceBudget.budget_initial]
  cases c <;> decide

/-- A proof by two-step induction avoids evaluating a long unary turn recursion in the kernel. -/
theorem even_turn (n : Nat) (c : Color) : ChessHorizonParity.turnAfter (2*n) c = c := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ]
    change ChessHorizonParity.turnAfter (2*n) c.other.other = _
    have hh : c.other.other = c := by cases c <;> rfl
    rwa [hh]

theorem exact_at_root {r : ResetBudget} (member : r.domain initial.pos) (n : Nat)
    (hw : horizon r .white initial = 2*n) (hb : horizon r .black initial = 2*n) :
    (type_of% @OMA.S_wp_first_move_advantage_in_chess.main) ↔
      Held .white (2*n+1) initial ∧ Held .black (2*n) initial := by
  change (Guarantees .white (nonloss .white) initial ∧ Guarantees .black (nonloss .black) initial) ↔ _
  rw [exact_at r .white initial member, exact_at r .black initial member, hw, hb]
  apply and_congr_right
  intro _
  apply ChessHorizonParity.skip_last
  change ChessHorizonParity.turnAfter (2*n) .white ≠ .black
  rw [even_turn]
  decide

theorem search_at_root (w b : Nat)
    (bounds : (type_of% @OMA.S_wp_first_move_advantage_in_chess.main) ↔
      Held .white w initial ∧ Held .black b initial) :
    (type_of% @OMA.S_wp_first_move_advantage_in_chess.main) ↔
      (ChessPawnRoomEndgameSearch.evaluate .white w initial &&
       ChessPawnRoomEndgameSearch.evaluate .black b initial) = true := by
  rw [Bool.and_eq_true]
  simp only [ChessPawnRoomEndgameSearch.evaluate_eq _ _ _ ChessIrreversible.initial_past,
    ChessPrunedSearch.solve_eq, ChessCompactSearch.search_spec _ _ _ ChessIrreversible.initial_past]
  exact bounds

theorem reduced_root : (type_of% @OMA.S_wp_first_move_advantage_in_chess.main) ↔
    Held .white 12601 initial ∧ Held .black 12600 initial :=
  exact_at_root (r := resources) initial_valid 6300 (initial_horizon _) (initial_horizon _)

theorem exact_search : (type_of% @OMA.S_wp_first_move_advantage_in_chess.main) ↔
    (ChessPawnRoomEndgameSearch.evaluate .white 12601 initial &&
     ChessPawnRoomEndgameSearch.evaluate .black 12600 initial) = true :=
  search_at_root _ _ reduced_root

#print axioms reduced_root
#print axioms exact_search
end ChessClaimRoot
