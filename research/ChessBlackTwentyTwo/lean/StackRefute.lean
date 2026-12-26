import MateChecker
import StackMate

/-! Exact kernel proof for the fourth blocking/capture choice:
after Nxb8 the second rook on b3 can give the previously proved
stacked mate. This transfers the geometric theorem to concrete
finite-budget claims without a native computation axiom. -/
namespace ChessStaticThreshold
open ChessB7Rules ChessB7Decisions
open ChessB7Retreat (upper exteriorWhite)

theorem stack_matches_by (p : Position) (k : ChessStackMate.Case)
    (up : ∀ s, upper s → p.board s = ChessStackMate.layout k s)
    (pin : p.board ChessStackMate.a4 = some (ChessStackMate.pin k))
    (noBlack : ∀ s, ¬ upper s → (p.board s).map Piece.color ≠ some .black) :
    ChessStackMate.Matches p.board k := by
  refine ⟨up,pin,?_⟩
  intro s pc hu h
  have n := noBlack s hu
  rw [h] at n
  cases hc : pc.color
  · rfl
  · simp [hc] at n

theorem immediate_stack_refutes (p : Position) (m : Move) (k : ChessStackMate.Case)
    (d q w : Nat) (pos : 0 < d) (hm : Legal p m)
    (cap : landingCapture p m ≤ q) (low : lowerCharge m ≤ w)
    (turn : (play p m).turn = .black)
    (matchH : ChessStackMate.Matches (play p m).board k) :
    ¬ FiniteRounds p d q w := by
  intro safe
  have nm := ((finite_step p d q w).mp safe pos m hm cap low).1
  exact nm (ChessStackMate.stacked_mate (play p m) k turn matchH) turn

#print axioms immediate_stack_refutes
end ChessStaticThreshold
