import ChessFourPlyPerpetual
import ChessDefenseAdvance

/-! No direct forced-reply cycle of the certified kind can start at the initial board. -/
namespace ChessOpeningCycleLimit
open OMA.S_wp_first_move_advantage_in_chess ChessFourPlyPerpetual ChessBlackOpeningPolicy
open ChessDefenseAdvance ChessMoveDecisions ChessExecutable
set_option maxRecDepth 8192
set_option maxHeartbeats 3200000

theorem two_black_replies (m : Move) (hm : Legal initial.pos m) :
    Legal (play initial.pos m) knightOut ∧ Legal (play initial.pos m) nf6 := by
  obtain ⟨i,rfl⟩ := every_opener hm
  have check : ∀ i, Legal (play initial.pos (opener i)) knightOut ∧
      Legal (play initial.pos (opener i)) nf6 := by decide
  exact check i

theorem no_direct_cycle (w : Cycle .white) : w.p ≠ initial.pos := by
  intro p
  have first : Legal initial.pos w.a := p ▸ w.l₁
  obtain ⟨left,right⟩ := two_black_replies w.a first
  rw [← p,w.h₁] at left right
  have distinct : knightOut ≠ nf6 := fun h =>
    (by decide : knightOut.src ≠ nf6.src) (congrArg Move.src h)
  exact distinct ((w.only₂ knightOut left).trans (w.only₂ nf6 right).symm)

#print axioms no_direct_cycle
end ChessOpeningCycleLimit
