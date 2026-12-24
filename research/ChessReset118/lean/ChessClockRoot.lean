import ChessClockRepetition
import ChessClockDefense
import ChessClockRegions

/-! Exact elimination of position repetitions for the outcome of a fresh
position. Both the defender and a mating opponent retain their complete draw
rights in the official guarantee on the left. -/
namespace ChessClockRoot
open OMA.S_wp_first_move_advantage_in_chess ChessBoundedSearch ChessClockAttack ChessClockRegions

theorem fresh (c : Color) (p : Position) (k : Nat) :
    Guarantees c (nonloss c) (⟨p,k,[]⟩ : Game) ↔ ¬ Attack c p k := by
  constructor
  · intro safe attack
    apply ChessClockDefense.loss_incompatible (g := (⟨p,k,[]⟩ : Game)) _ safe
    by_cases small : k ≤ 150
    · exact ChessClockRepetition.wins c _ attack (le_credit attack small) (by intro q mem; cases mem)
    · cases attack with
      | mate t mate => exact .ended (.inl ⟨mate,by change winOf c.other = winOf p.turn.other; rw [t]⟩) rfl
      | own _ _ limit _ _ => omega
      | reply _ _ limit _ _ => omega
  · exact ChessClockDefense.safe_of_not_attack c (⟨p,k,[]⟩ : Game)

theorem after_reset {g : Game} (past : ChessIrreversible.Past g) {m : Move}
    (legal : Legal g.pos m) (zero : (g.next m).clock = 0) (c : Color) :
    Guarantees c (nonloss c) (g.next m) ↔ ¬ Attack c (play g.pos m) 0 := by
  rw [(ChessCompactSearch.next_agrees past legal).guarantees]
  rw [ChessCompactSearch.next,if_pos zero]
  have eq : {(g.next m) with earlier := []} = (⟨play g.pos m,0,[]⟩ : Game) := by
    change Game.mk _ (g.next m).clock [] = _
    rw [zero]; rfl
  rw [eq,fresh]

theorem exact_root : (type_of% @OMA.S_wp_first_move_advantage_in_chess.main) ↔
    ¬ Attack .white initial.pos 0 ∧ ¬ Attack .black initial.pos 0 := by
  exact and_congr (fresh .white initial.pos 0) (fresh .black initial.pos 0)

/-- The conjunction on the right is definitionally the pair of R3 obligations. -/
theorem region_root : (type_of% @OMA.S_wp_first_move_advantage_in_chess.main) ↔
    Region .white initial.pos 0 ∧ Region .black initial.pos 0 := by
  rw [exact_root,region_iff_no_attack,region_iff_no_attack]

#print axioms fresh
#print axioms after_reset
#print axioms region_root
end ChessClockRoot

