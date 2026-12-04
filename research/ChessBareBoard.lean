import ChessSafetyGraph

/-! Read a compact board with a four-bit piece code per square, a1 first. Strategy
positions have no remaining castling or en passant rights. Every edge compares
its decoded board and rule metadata with the official play function. -/
namespace ChessBareStrategy
open OMA.S_wp_first_move_advantage_in_chess

def unpackPiece : Nat → Option Piece
  | 1 => some ⟨.white,.king⟩
  | 2 => some ⟨.white,.queen⟩
  | 3 => some ⟨.white,.rook⟩
  | 4 => some ⟨.white,.bishop⟩
  | 5 => some ⟨.white,.knight⟩
  | 6 => some ⟨.white,.pawn⟩
  | 7 => some ⟨.black,.king⟩
  | 8 => some ⟨.black,.queen⟩
  | 9 => some ⟨.black,.rook⟩
  | 10 => some ⟨.black,.bishop⟩
  | 11 => some ⟨.black,.knight⟩
  | 12 => some ⟨.black,.pawn⟩
  | _ => none

def position (word : Nat) (turn : Color) : Position :=
  ⟨fun s => unpackPiece ((word >>> (4*(s.2.val*8+s.1.val))) % 16),turn,fun _ => false,fun _ => false,none⟩

end ChessBareStrategy
