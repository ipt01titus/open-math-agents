import ChessResourceBudget

/-! File obstructions and the two events that can remove them. -/
namespace ChessFacingFiles
open OMA.S_wp_first_move_advantage_in_chess

/-- Some white pawn is strictly below some black pawn on this file. -/
def Facing (p : Position) (f : Fin 8) : Prop :=
  ∃ w b : Fin 8, w < b ∧ p.board (f,w) = some ⟨.white,.pawn⟩ ∧
    p.board (f,b) = some ⟨.black,.pawn⟩

instance (p : Position) (f : Fin 8) : Decidable (Facing p f) := by
  unfold Facing
  infer_instance

def DiagonalPawn (p : Position) (m : Move) : Prop :=
  p.board m.src = some ⟨p.turn,.pawn⟩ ∧ m.src.1 ≠ m.dst.1

def TakesPawn (p : Position) (m : Move) : Prop :=
  ∃ s : Square, (s = m.dst ∨ DiagonalPawn p m) ∧
    p.board s = some ⟨p.turn.other,.pawn⟩ ∧
    (play p m).board s ≠ some ⟨p.turn.other,.pawn⟩ ∧
    0 < ChessResourceBudget.distance p.turn.other s

instance (p : Position) (m : Move) : Decidable (DiagonalPawn p m) := by
  unfold DiagonalPawn
  infer_instance

instance (p : Position) (m : Move) : Decidable (TakesPawn p m) := by
  unfold TakesPawn
  infer_instance

end ChessFacingFiles
