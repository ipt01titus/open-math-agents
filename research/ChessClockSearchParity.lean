import ChessClockSearchTight

/-! When a new search leaf has the attacker on turn it cannot be a mate of the
defender. This removes one unnecessary ply from Black's root test. -/

namespace ChessClockSearchParity
open OMA.S_wp_first_move_advantage_in_chess ChessClockSearch ChessPrunedSearch ChessHorizonParity

theorem skip (c : Color) (n : Nat) (p : Position) (k : Nat) (turn : turnAfter n p.turn ≠ c) :
    test c (n+1) p k = test c n p k := by
  induction n generalizing p k with
  | zero =>
    change p.turn ≠ c at turn
    simp [test, turn, some_spec]
  | succ n ih =>
    have child (m : Move) : test c (n+1) (snapshot (play p m)) (ChessClockAttack.nextClock p m k) =
        test c n (snapshot (play p m)) (ChessClockAttack.nextClock p m k) := by
      apply ih
      rw [snapshot_eq]
      exact turn
    conv_lhs => rw [test]
    conv_rhs => rw [test]
    simp only [child]

theorem skip_initial :
    test .black 11801 initial.pos 0 = test .black 11800 initial.pos 0 :=
  skip .black (2*5900) _ _ (by rw [ChessClaimRoot.even_turn]; decide)
theorem root_iff : (type_of% @OMA.S_wp_first_move_advantage_in_chess.main) ↔
    test .white 11801 initial.pos 0 = false ∧ test .black 11800 initial.pos 0 = false := by
  exact ChessClockSearchTight.root_iff.trans
    (and_congr Iff.rfl (Iff.of_eq (congrArg (fun b => b = false) skip_initial)))

#print axioms root_iff
end ChessClockSearchParity
