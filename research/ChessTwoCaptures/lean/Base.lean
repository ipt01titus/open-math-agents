import MoveEffect
import Thirty
namespace TwoCapture
open OMA.S_wp_first_move_advantage_in_chess FirstCapture

def strike (d : Color) (s : Square) :=
  KnightJump s (3,passedRank d) ∨ KnightJump s (5,passedRank d)
instance (d : Color) (s : Square) : Decidable (strike d s) := by
  unfold strike KnightJump; infer_instance

def Sparse (d : Color) (b : Board) := ∀ a, strike d a → b a = some ⟨d.other,.knight⟩ →
  (∀ f, b (f,pawnRank d.other) = some ⟨d.other,.pawn⟩) ∧
  (∀ s, (b s).map Piece.color = some d.other → s ≠ a →
    s.2 = homeRank d.other ∨ s.2 = pawnRank d.other)
instance (d : Color) (b : Board) : Decidable (Sparse d b) := by unfold Sparse; infer_instance
theorem sparse_elim {d : Color} {b : Board} (h : Sparse d b) :
    ∀ a, strike d a → b a = some ⟨d.other,.knight⟩ →
    (∀ f, b (f,pawnRank d.other) = some ⟨d.other,.pawn⟩) ∧
    (∀ s pc, b s = some pc → pc.color = d.other → s ≠ a →
    s.2 = homeRank d.other ∨ s.2 = pawnRank d.other) := by
  intro a k e
  exact ⟨(h a k e).1,fun s pc f col => (h a k e).2 s (by rw [f,Option.map_some,col])⟩

def inside (d : Color) (s : Square) := s.2 = homeRank d ∨ s.2 = pawnRank d ∨
    (s.2 = passedRank d ∧ s.1 ≠ 0)
instance (d : Color) (s : Square) : Decidable (inside d s) := by unfold inside; infer_instance

def opening (d : Color) (s : Square) : Option Piece :=
  if s.2 = homeRank d then
    if s.1 = 1 ∨ s.1 = 6 then none else some ⟨d,backRank s.1⟩
  else if s.2 = pawnRank d then some ⟨d,.pawn⟩
  else if s.2 = passedRank d ∧ (s.1 = 2 ∨ s.1 = 7) then some ⟨d,.knight⟩
  else none

def StartPos (d : Color) (p : Position) :=
  p.turn = d.other ∧ p.enPassant = none ∧
  (∀ s, if inside d s then p.board s = opening d s else (p.board s).map Piece.color ≠ some d) ∧
  Sparse d p.board
instance (d : Color) (p : Position) : Decidable (StartPos d p) := by
  unfold StartPos; infer_instance

end TwoCapture
