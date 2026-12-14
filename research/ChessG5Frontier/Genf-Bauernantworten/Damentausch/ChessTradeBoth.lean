import ChessTradeResult
import ChessTradeWhite

namespace ChessTrade
open OMA.S_wp_first_move_advantage_in_chess ChessRestart ChessGenevaCover
open ChessFiniteFrontier ChessBoundedSearch

/-- Two numerical premises, one for each mating direction. Held counts the current position. -/
theorem bothTwelve (defence : ∀ r ∈ rows, Need Exclusion r)
    (development : ∀ b, Legal trade.pos b →
      KnightNeed (trade.next b).pos (fun p => ¬ BoardMate .white 14 p)) :
    ∀ b, Legal trade.pos b →
      Held .white 17 (trade.next b) ∧ Held .black 16 (trade.next b) :=
  fun b lb => ⟨white_short b lb (development b lb),throughTwelve defence b lb⟩

/-- The stronger unbounded premises would establish a draw after Qxe7+ itself. -/
theorem drawAfterTrade (defence : ∀ r ∈ rows, Need Fresh r)
    (development : ∀ b, Legal trade.pos b →
      KnightNeed (trade.next b).pos (fun p => Safe .white ⟨p,0,[]⟩)) :
    Safe .white trade ∧ Safe .black trade := by
  have leg : Legal trade.pos ⟨(6,7),(4,6),none⟩ := (recaptures _).mpr (by decide +kernel)
  exact ⟨ChessPawnRepairs.face (by intro h; cases h) leg
    (fun b lb => white_full b lb (development b lb)),
    ChessPawnRepairs.pick rfl leg (full defence _ leg)⟩

#print axioms bothTwelve
#print axioms drawAfterTrade
end ChessTrade
