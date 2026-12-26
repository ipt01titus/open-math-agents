import Decisions

/-! Flat position snapshots for the legal 39-ply example.
Each snapshot is checked against the exact preceding play operation.
This prevents repeated kernel reduction of a deeply nested board. -/
namespace ChessB7Counterexample
open ChessB7Rules ChessB7Decisions
abbrev mv (f r g s : Fin 8) : Move := ⟨(f,r),(g,s),none⟩
def snap (cells : Array (Option Piece)) (turn : Color)
    (ws wl bs bl : Bool) (ep : Option Square) : Position where
  board := fun s => (cells[s.1.val + 8*s.2.val]?).getD none
  turn := turn
  castleShort := fun c => match c with | .white => ws | .black => bs
  castleLong := fun c => match c with | .white => wl | .black => bl
  enPassant := ep

theorem position_ext {p q : Position}
    (hb : ∀ s, p.board s = q.board s) (ht : p.turn = q.turn)
    (hs : ∀ c, p.castleShort c = q.castleShort c)
    (hl : ∀ c, p.castleLong c = q.castleLong c)
    (he : p.enPassant = q.enPassant) : p = q := by
  have B := funext hb
  have S := funext hs
  have L := funext hl
  cases p
  cases q
  simp_all

def landed (p : Position) (m : Move) : Prop :=
  p.turn = .white ∧ 4 ≤ m.dst.2.val
instance (p : Position) (m : Move) : Decidable (landed p m) := by
  unfold landed
  infer_instance

def hit (p : Position) (m : Move) : Prop :=
  landed p m ∧ (p.board m.dst ≠ none ∨
    (p.board m.src = some ⟨p.turn, .pawn⟩ ∧ m.src.1 ≠ m.dst.1))
instance (p : Position) (m : Move) : Decidable (hit p m) := by
  unfold hit
  infer_instance

set_option maxHeartbeats 6000000
set_option maxRecDepth 32768

def p00 : Position :=
  snap #[
   some ⟨.white, .rook⟩, some ⟨.white, .knight⟩, some ⟨.white, .bishop⟩, some ⟨.white, .queen⟩, some ⟨.white, .king⟩, some ⟨.white, .bishop⟩, some ⟨.white, .knight⟩, some ⟨.white, .rook⟩,
   some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩,
   none, none, none, none, none, none, none, none,
   none, none, none, none, none, none, none, none,
   none, none, none, none, none, none, none, none,
   none, none, none, none, none, none, none, none,
   some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩,
   some ⟨.black, .rook⟩, some ⟨.black, .knight⟩, some ⟨.black, .bishop⟩, some ⟨.black, .queen⟩, some ⟨.black, .king⟩, some ⟨.black, .bishop⟩, some ⟨.black, .knight⟩, some ⟨.black, .rook⟩] .white true true true true (none)

def m00 : Move := mv 4 1 4 2

def p01 : Position :=
  snap #[
   some ⟨.white, .rook⟩, some ⟨.white, .knight⟩, some ⟨.white, .bishop⟩, some ⟨.white, .queen⟩, some ⟨.white, .king⟩, some ⟨.white, .bishop⟩, some ⟨.white, .knight⟩, some ⟨.white, .rook⟩,
   some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, none, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩,
   none, none, none, none, some ⟨.white, .pawn⟩, none, none, none,
   none, none, none, none, none, none, none, none,
   none, none, none, none, none, none, none, none,
   none, none, none, none, none, none, none, none,
   some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩,
   some ⟨.black, .rook⟩, some ⟨.black, .knight⟩, some ⟨.black, .bishop⟩, some ⟨.black, .queen⟩, some ⟨.black, .king⟩, some ⟨.black, .bishop⟩, some ⟨.black, .knight⟩, some ⟨.black, .rook⟩] .black true true true true (none)

def m01 : Move := mv 1 7 2 5

def p02 : Position :=
  snap #[
   some ⟨.white, .rook⟩, some ⟨.white, .knight⟩, some ⟨.white, .bishop⟩, some ⟨.white, .queen⟩, some ⟨.white, .king⟩, some ⟨.white, .bishop⟩, some ⟨.white, .knight⟩, some ⟨.white, .rook⟩,
   some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, none, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩,
   none, none, none, none, some ⟨.white, .pawn⟩, none, none, none,
   none, none, none, none, none, none, none, none,
   none, none, none, none, none, none, none, none,
   none, none, some ⟨.black, .knight⟩, none, none, none, none, none,
   some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩,
   some ⟨.black, .rook⟩, none, some ⟨.black, .bishop⟩, some ⟨.black, .queen⟩, some ⟨.black, .king⟩, some ⟨.black, .bishop⟩, some ⟨.black, .knight⟩, some ⟨.black, .rook⟩] .white true true true true (none)

def m02 : Move := mv 5 0 2 3

def p03 : Position :=
  snap #[
   some ⟨.white, .rook⟩, some ⟨.white, .knight⟩, some ⟨.white, .bishop⟩, some ⟨.white, .queen⟩, some ⟨.white, .king⟩, none, some ⟨.white, .knight⟩, some ⟨.white, .rook⟩,
   some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, none, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩,
   none, none, none, none, some ⟨.white, .pawn⟩, none, none, none,
   none, none, some ⟨.white, .bishop⟩, none, none, none, none, none,
   none, none, none, none, none, none, none, none,
   none, none, some ⟨.black, .knight⟩, none, none, none, none, none,
   some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩,
   some ⟨.black, .rook⟩, none, some ⟨.black, .bishop⟩, some ⟨.black, .queen⟩, some ⟨.black, .king⟩, some ⟨.black, .bishop⟩, some ⟨.black, .knight⟩, some ⟨.black, .rook⟩] .black true true true true (none)

def m03 : Move := mv 3 6 3 5

def p04 : Position :=
  snap #[
   some ⟨.white, .rook⟩, some ⟨.white, .knight⟩, some ⟨.white, .bishop⟩, some ⟨.white, .queen⟩, some ⟨.white, .king⟩, none, some ⟨.white, .knight⟩, some ⟨.white, .rook⟩,
   some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, none, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩,
   none, none, none, none, some ⟨.white, .pawn⟩, none, none, none,
   none, none, some ⟨.white, .bishop⟩, none, none, none, none, none,
   none, none, none, none, none, none, none, none,
   none, none, some ⟨.black, .knight⟩, some ⟨.black, .pawn⟩, none, none, none, none,
   some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, none, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩,
   some ⟨.black, .rook⟩, none, some ⟨.black, .bishop⟩, some ⟨.black, .queen⟩, some ⟨.black, .king⟩, some ⟨.black, .bishop⟩, some ⟨.black, .knight⟩, some ⟨.black, .rook⟩] .white true true true true (none)

def m04 : Move := mv 2 3 1 2

def p05 : Position :=
  snap #[
   some ⟨.white, .rook⟩, some ⟨.white, .knight⟩, some ⟨.white, .bishop⟩, some ⟨.white, .queen⟩, some ⟨.white, .king⟩, none, some ⟨.white, .knight⟩, some ⟨.white, .rook⟩,
   some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, none, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩,
   none, some ⟨.white, .bishop⟩, none, none, some ⟨.white, .pawn⟩, none, none, none,
   none, none, none, none, none, none, none, none,
   none, none, none, none, none, none, none, none,
   none, none, some ⟨.black, .knight⟩, some ⟨.black, .pawn⟩, none, none, none, none,
   some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, none, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩,
   some ⟨.black, .rook⟩, none, some ⟨.black, .bishop⟩, some ⟨.black, .queen⟩, some ⟨.black, .king⟩, some ⟨.black, .bishop⟩, some ⟨.black, .knight⟩, some ⟨.black, .rook⟩] .black true true true true (none)

def m05 : Move := mv 2 7 4 5

def p06 : Position :=
  snap #[
   some ⟨.white, .rook⟩, some ⟨.white, .knight⟩, some ⟨.white, .bishop⟩, some ⟨.white, .queen⟩, some ⟨.white, .king⟩, none, some ⟨.white, .knight⟩, some ⟨.white, .rook⟩,
   some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, none, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩,
   none, some ⟨.white, .bishop⟩, none, none, some ⟨.white, .pawn⟩, none, none, none,
   none, none, none, none, none, none, none, none,
   none, none, none, none, none, none, none, none,
   none, none, some ⟨.black, .knight⟩, some ⟨.black, .pawn⟩, some ⟨.black, .bishop⟩, none, none, none,
   some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, none, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩,
   some ⟨.black, .rook⟩, none, none, some ⟨.black, .queen⟩, some ⟨.black, .king⟩, some ⟨.black, .bishop⟩, some ⟨.black, .knight⟩, some ⟨.black, .rook⟩] .white true true true true (none)

def m06 : Move := mv 1 2 0 3

def p07 : Position :=
  snap #[
   some ⟨.white, .rook⟩, some ⟨.white, .knight⟩, some ⟨.white, .bishop⟩, some ⟨.white, .queen⟩, some ⟨.white, .king⟩, none, some ⟨.white, .knight⟩, some ⟨.white, .rook⟩,
   some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, none, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩,
   none, none, none, none, some ⟨.white, .pawn⟩, none, none, none,
   some ⟨.white, .bishop⟩, none, none, none, none, none, none, none,
   none, none, none, none, none, none, none, none,
   none, none, some ⟨.black, .knight⟩, some ⟨.black, .pawn⟩, some ⟨.black, .bishop⟩, none, none, none,
   some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, none, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩,
   some ⟨.black, .rook⟩, none, none, some ⟨.black, .queen⟩, some ⟨.black, .king⟩, some ⟨.black, .bishop⟩, some ⟨.black, .knight⟩, some ⟨.black, .rook⟩] .black true true true true (none)

def m07 : Move := mv 6 7 5 5

def p08 : Position :=
  snap #[
   some ⟨.white, .rook⟩, some ⟨.white, .knight⟩, some ⟨.white, .bishop⟩, some ⟨.white, .queen⟩, some ⟨.white, .king⟩, none, some ⟨.white, .knight⟩, some ⟨.white, .rook⟩,
   some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, none, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩,
   none, none, none, none, some ⟨.white, .pawn⟩, none, none, none,
   some ⟨.white, .bishop⟩, none, none, none, none, none, none, none,
   none, none, none, none, none, none, none, none,
   none, none, some ⟨.black, .knight⟩, some ⟨.black, .pawn⟩, some ⟨.black, .bishop⟩, some ⟨.black, .knight⟩, none, none,
   some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, none, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩,
   some ⟨.black, .rook⟩, none, none, some ⟨.black, .queen⟩, some ⟨.black, .king⟩, some ⟨.black, .bishop⟩, none, some ⟨.black, .rook⟩] .white true true true true (none)

def m08 : Move := mv 1 0 0 2

def p09 : Position :=
  snap #[
   some ⟨.white, .rook⟩, none, some ⟨.white, .bishop⟩, some ⟨.white, .queen⟩, some ⟨.white, .king⟩, none, some ⟨.white, .knight⟩, some ⟨.white, .rook⟩,
   some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, none, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩,
   some ⟨.white, .knight⟩, none, none, none, some ⟨.white, .pawn⟩, none, none, none,
   some ⟨.white, .bishop⟩, none, none, none, none, none, none, none,
   none, none, none, none, none, none, none, none,
   none, none, some ⟨.black, .knight⟩, some ⟨.black, .pawn⟩, some ⟨.black, .bishop⟩, some ⟨.black, .knight⟩, none, none,
   some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, none, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩,
   some ⟨.black, .rook⟩, none, none, some ⟨.black, .queen⟩, some ⟨.black, .king⟩, some ⟨.black, .bishop⟩, none, some ⟨.black, .rook⟩] .black true true true true (none)

def m09 : Move := mv 3 7 3 6

def p10 : Position :=
  snap #[
   some ⟨.white, .rook⟩, none, some ⟨.white, .bishop⟩, some ⟨.white, .queen⟩, some ⟨.white, .king⟩, none, some ⟨.white, .knight⟩, some ⟨.white, .rook⟩,
   some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, none, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩,
   some ⟨.white, .knight⟩, none, none, none, some ⟨.white, .pawn⟩, none, none, none,
   some ⟨.white, .bishop⟩, none, none, none, none, none, none, none,
   none, none, none, none, none, none, none, none,
   none, none, some ⟨.black, .knight⟩, some ⟨.black, .pawn⟩, some ⟨.black, .bishop⟩, some ⟨.black, .knight⟩, none, none,
   some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .queen⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩,
   some ⟨.black, .rook⟩, none, none, none, some ⟨.black, .king⟩, some ⟨.black, .bishop⟩, none, some ⟨.black, .rook⟩] .white true true true true (none)

def m10 : Move := mv 3 1 3 2

def p11 : Position :=
  snap #[
   some ⟨.white, .rook⟩, none, some ⟨.white, .bishop⟩, some ⟨.white, .queen⟩, some ⟨.white, .king⟩, none, some ⟨.white, .knight⟩, some ⟨.white, .rook⟩,
   some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, none, none, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩,
   some ⟨.white, .knight⟩, none, none, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, none, none, none,
   some ⟨.white, .bishop⟩, none, none, none, none, none, none, none,
   none, none, none, none, none, none, none, none,
   none, none, some ⟨.black, .knight⟩, some ⟨.black, .pawn⟩, some ⟨.black, .bishop⟩, some ⟨.black, .knight⟩, none, none,
   some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .queen⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩,
   some ⟨.black, .rook⟩, none, none, none, some ⟨.black, .king⟩, some ⟨.black, .bishop⟩, none, some ⟨.black, .rook⟩] .black true true true true (none)

def m11 : Move := mv 0 7 2 7

def p12 : Position :=
  snap #[
   some ⟨.white, .rook⟩, none, some ⟨.white, .bishop⟩, some ⟨.white, .queen⟩, some ⟨.white, .king⟩, none, some ⟨.white, .knight⟩, some ⟨.white, .rook⟩,
   some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, none, none, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩,
   some ⟨.white, .knight⟩, none, none, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, none, none, none,
   some ⟨.white, .bishop⟩, none, none, none, none, none, none, none,
   none, none, none, none, none, none, none, none,
   none, none, some ⟨.black, .knight⟩, some ⟨.black, .pawn⟩, some ⟨.black, .bishop⟩, some ⟨.black, .knight⟩, none, none,
   some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .queen⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩,
   none, none, some ⟨.black, .rook⟩, none, some ⟨.black, .king⟩, some ⟨.black, .bishop⟩, none, some ⟨.black, .rook⟩] .white true true true false (none)

def m12 : Move := mv 2 0 3 1

def p13 : Position :=
  snap #[
   some ⟨.white, .rook⟩, none, none, some ⟨.white, .queen⟩, some ⟨.white, .king⟩, none, some ⟨.white, .knight⟩, some ⟨.white, .rook⟩,
   some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .bishop⟩, none, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩,
   some ⟨.white, .knight⟩, none, none, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, none, none, none,
   some ⟨.white, .bishop⟩, none, none, none, none, none, none, none,
   none, none, none, none, none, none, none, none,
   none, none, some ⟨.black, .knight⟩, some ⟨.black, .pawn⟩, some ⟨.black, .bishop⟩, some ⟨.black, .knight⟩, none, none,
   some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .queen⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩,
   none, none, some ⟨.black, .rook⟩, none, some ⟨.black, .king⟩, some ⟨.black, .bishop⟩, none, some ⟨.black, .rook⟩] .black true true true false (none)

def m13 : Move := mv 2 7 0 7

def p14 : Position :=
  snap #[
   some ⟨.white, .rook⟩, none, none, some ⟨.white, .queen⟩, some ⟨.white, .king⟩, none, some ⟨.white, .knight⟩, some ⟨.white, .rook⟩,
   some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .bishop⟩, none, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩,
   some ⟨.white, .knight⟩, none, none, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, none, none, none,
   some ⟨.white, .bishop⟩, none, none, none, none, none, none, none,
   none, none, none, none, none, none, none, none,
   none, none, some ⟨.black, .knight⟩, some ⟨.black, .pawn⟩, some ⟨.black, .bishop⟩, some ⟨.black, .knight⟩, none, none,
   some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .queen⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩,
   some ⟨.black, .rook⟩, none, none, none, some ⟨.black, .king⟩, some ⟨.black, .bishop⟩, none, some ⟨.black, .rook⟩] .white true true true false (none)

def m14 : Move := mv 2 1 2 3

def p15 : Position :=
  snap #[
   some ⟨.white, .rook⟩, none, none, some ⟨.white, .queen⟩, some ⟨.white, .king⟩, none, some ⟨.white, .knight⟩, some ⟨.white, .rook⟩,
   some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, none, some ⟨.white, .bishop⟩, none, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩,
   some ⟨.white, .knight⟩, none, none, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, none, none, none,
   some ⟨.white, .bishop⟩, none, some ⟨.white, .pawn⟩, none, none, none, none, none,
   none, none, none, none, none, none, none, none,
   none, none, some ⟨.black, .knight⟩, some ⟨.black, .pawn⟩, some ⟨.black, .bishop⟩, some ⟨.black, .knight⟩, none, none,
   some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .queen⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩,
   some ⟨.black, .rook⟩, none, none, none, some ⟨.black, .king⟩, some ⟨.black, .bishop⟩, none, some ⟨.black, .rook⟩] .black true true true false (some (2,2))

def m15 : Move := mv 0 7 2 7

def p16 : Position :=
  snap #[
   some ⟨.white, .rook⟩, none, none, some ⟨.white, .queen⟩, some ⟨.white, .king⟩, none, some ⟨.white, .knight⟩, some ⟨.white, .rook⟩,
   some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, none, some ⟨.white, .bishop⟩, none, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩,
   some ⟨.white, .knight⟩, none, none, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, none, none, none,
   some ⟨.white, .bishop⟩, none, some ⟨.white, .pawn⟩, none, none, none, none, none,
   none, none, none, none, none, none, none, none,
   none, none, some ⟨.black, .knight⟩, some ⟨.black, .pawn⟩, some ⟨.black, .bishop⟩, some ⟨.black, .knight⟩, none, none,
   some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .queen⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩,
   none, none, some ⟨.black, .rook⟩, none, some ⟨.black, .king⟩, some ⟨.black, .bishop⟩, none, some ⟨.black, .rook⟩] .white true true true false (none)

def m16 : Move := mv 0 0 2 0

def p17 : Position :=
  snap #[
   none, none, some ⟨.white, .rook⟩, some ⟨.white, .queen⟩, some ⟨.white, .king⟩, none, some ⟨.white, .knight⟩, some ⟨.white, .rook⟩,
   some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, none, some ⟨.white, .bishop⟩, none, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩,
   some ⟨.white, .knight⟩, none, none, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, none, none, none,
   some ⟨.white, .bishop⟩, none, some ⟨.white, .pawn⟩, none, none, none, none, none,
   none, none, none, none, none, none, none, none,
   none, none, some ⟨.black, .knight⟩, some ⟨.black, .pawn⟩, some ⟨.black, .bishop⟩, some ⟨.black, .knight⟩, none, none,
   some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .queen⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩,
   none, none, some ⟨.black, .rook⟩, none, some ⟨.black, .king⟩, some ⟨.black, .bishop⟩, none, some ⟨.black, .rook⟩] .black true false true false (none)

def m17 : Move := mv 2 7 0 7

def p18 : Position :=
  snap #[
   none, none, some ⟨.white, .rook⟩, some ⟨.white, .queen⟩, some ⟨.white, .king⟩, none, some ⟨.white, .knight⟩, some ⟨.white, .rook⟩,
   some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, none, some ⟨.white, .bishop⟩, none, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩,
   some ⟨.white, .knight⟩, none, none, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, none, none, none,
   some ⟨.white, .bishop⟩, none, some ⟨.white, .pawn⟩, none, none, none, none, none,
   none, none, none, none, none, none, none, none,
   none, none, some ⟨.black, .knight⟩, some ⟨.black, .pawn⟩, some ⟨.black, .bishop⟩, some ⟨.black, .knight⟩, none, none,
   some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .queen⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩,
   some ⟨.black, .rook⟩, none, none, none, some ⟨.black, .king⟩, some ⟨.black, .bishop⟩, none, some ⟨.black, .rook⟩] .white true false true false (none)

def m18 : Move := mv 2 0 2 2

def p19 : Position :=
  snap #[
   none, none, none, some ⟨.white, .queen⟩, some ⟨.white, .king⟩, none, some ⟨.white, .knight⟩, some ⟨.white, .rook⟩,
   some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, none, some ⟨.white, .bishop⟩, none, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩,
   some ⟨.white, .knight⟩, none, some ⟨.white, .rook⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, none, none, none,
   some ⟨.white, .bishop⟩, none, some ⟨.white, .pawn⟩, none, none, none, none, none,
   none, none, none, none, none, none, none, none,
   none, none, some ⟨.black, .knight⟩, some ⟨.black, .pawn⟩, some ⟨.black, .bishop⟩, some ⟨.black, .knight⟩, none, none,
   some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .queen⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩,
   some ⟨.black, .rook⟩, none, none, none, some ⟨.black, .king⟩, some ⟨.black, .bishop⟩, none, some ⟨.black, .rook⟩] .black true false true false (none)

def m19 : Move := mv 0 7 2 7

def p20 : Position :=
  snap #[
   none, none, none, some ⟨.white, .queen⟩, some ⟨.white, .king⟩, none, some ⟨.white, .knight⟩, some ⟨.white, .rook⟩,
   some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, none, some ⟨.white, .bishop⟩, none, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩,
   some ⟨.white, .knight⟩, none, some ⟨.white, .rook⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, none, none, none,
   some ⟨.white, .bishop⟩, none, some ⟨.white, .pawn⟩, none, none, none, none, none,
   none, none, none, none, none, none, none, none,
   none, none, some ⟨.black, .knight⟩, some ⟨.black, .pawn⟩, some ⟨.black, .bishop⟩, some ⟨.black, .knight⟩, none, none,
   some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .queen⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩,
   none, none, some ⟨.black, .rook⟩, none, some ⟨.black, .king⟩, some ⟨.black, .bishop⟩, none, some ⟨.black, .rook⟩] .white true false true false (none)

def m20 : Move := mv 2 2 1 2

def p21 : Position :=
  snap #[
   none, none, none, some ⟨.white, .queen⟩, some ⟨.white, .king⟩, none, some ⟨.white, .knight⟩, some ⟨.white, .rook⟩,
   some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, none, some ⟨.white, .bishop⟩, none, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩,
   some ⟨.white, .knight⟩, some ⟨.white, .rook⟩, none, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, none, none, none,
   some ⟨.white, .bishop⟩, none, some ⟨.white, .pawn⟩, none, none, none, none, none,
   none, none, none, none, none, none, none, none,
   none, none, some ⟨.black, .knight⟩, some ⟨.black, .pawn⟩, some ⟨.black, .bishop⟩, some ⟨.black, .knight⟩, none, none,
   some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .queen⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩,
   none, none, some ⟨.black, .rook⟩, none, some ⟨.black, .king⟩, some ⟨.black, .bishop⟩, none, some ⟨.black, .rook⟩] .black true false true false (none)

def m21 : Move := mv 2 7 0 7

def p22 : Position :=
  snap #[
   none, none, none, some ⟨.white, .queen⟩, some ⟨.white, .king⟩, none, some ⟨.white, .knight⟩, some ⟨.white, .rook⟩,
   some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, none, some ⟨.white, .bishop⟩, none, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩,
   some ⟨.white, .knight⟩, some ⟨.white, .rook⟩, none, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, none, none, none,
   some ⟨.white, .bishop⟩, none, some ⟨.white, .pawn⟩, none, none, none, none, none,
   none, none, none, none, none, none, none, none,
   none, none, some ⟨.black, .knight⟩, some ⟨.black, .pawn⟩, some ⟨.black, .bishop⟩, some ⟨.black, .knight⟩, none, none,
   some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .queen⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩,
   some ⟨.black, .rook⟩, none, none, none, some ⟨.black, .king⟩, some ⟨.black, .bishop⟩, none, some ⟨.black, .rook⟩] .white true false true false (none)

def m22 : Move := mv 1 2 1 3

def p23 : Position :=
  snap #[
   none, none, none, some ⟨.white, .queen⟩, some ⟨.white, .king⟩, none, some ⟨.white, .knight⟩, some ⟨.white, .rook⟩,
   some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, none, some ⟨.white, .bishop⟩, none, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩,
   some ⟨.white, .knight⟩, none, none, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, none, none, none,
   some ⟨.white, .bishop⟩, some ⟨.white, .rook⟩, some ⟨.white, .pawn⟩, none, none, none, none, none,
   none, none, none, none, none, none, none, none,
   none, none, some ⟨.black, .knight⟩, some ⟨.black, .pawn⟩, some ⟨.black, .bishop⟩, some ⟨.black, .knight⟩, none, none,
   some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .queen⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩,
   some ⟨.black, .rook⟩, none, none, none, some ⟨.black, .king⟩, some ⟨.black, .bishop⟩, none, some ⟨.black, .rook⟩] .black true false true false (none)

def m23 : Move := mv 0 7 2 7

def p24 : Position :=
  snap #[
   none, none, none, some ⟨.white, .queen⟩, some ⟨.white, .king⟩, none, some ⟨.white, .knight⟩, some ⟨.white, .rook⟩,
   some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, none, some ⟨.white, .bishop⟩, none, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩,
   some ⟨.white, .knight⟩, none, none, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, none, none, none,
   some ⟨.white, .bishop⟩, some ⟨.white, .rook⟩, some ⟨.white, .pawn⟩, none, none, none, none, none,
   none, none, none, none, none, none, none, none,
   none, none, some ⟨.black, .knight⟩, some ⟨.black, .pawn⟩, some ⟨.black, .bishop⟩, some ⟨.black, .knight⟩, none, none,
   some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .queen⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩,
   none, none, some ⟨.black, .rook⟩, none, some ⟨.black, .king⟩, some ⟨.black, .bishop⟩, none, some ⟨.black, .rook⟩] .white true false true false (none)

def m24 : Move := mv 4 2 4 3

def p25 : Position :=
  snap #[
   none, none, none, some ⟨.white, .queen⟩, some ⟨.white, .king⟩, none, some ⟨.white, .knight⟩, some ⟨.white, .rook⟩,
   some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, none, some ⟨.white, .bishop⟩, none, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩,
   some ⟨.white, .knight⟩, none, none, some ⟨.white, .pawn⟩, none, none, none, none,
   some ⟨.white, .bishop⟩, some ⟨.white, .rook⟩, some ⟨.white, .pawn⟩, none, some ⟨.white, .pawn⟩, none, none, none,
   none, none, none, none, none, none, none, none,
   none, none, some ⟨.black, .knight⟩, some ⟨.black, .pawn⟩, some ⟨.black, .bishop⟩, some ⟨.black, .knight⟩, none, none,
   some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .queen⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩,
   none, none, some ⟨.black, .rook⟩, none, some ⟨.black, .king⟩, some ⟨.black, .bishop⟩, none, some ⟨.black, .rook⟩] .black true false true false (none)

def m25 : Move := mv 2 7 0 7

def p26 : Position :=
  snap #[
   none, none, none, some ⟨.white, .queen⟩, some ⟨.white, .king⟩, none, some ⟨.white, .knight⟩, some ⟨.white, .rook⟩,
   some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, none, some ⟨.white, .bishop⟩, none, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩,
   some ⟨.white, .knight⟩, none, none, some ⟨.white, .pawn⟩, none, none, none, none,
   some ⟨.white, .bishop⟩, some ⟨.white, .rook⟩, some ⟨.white, .pawn⟩, none, some ⟨.white, .pawn⟩, none, none, none,
   none, none, none, none, none, none, none, none,
   none, none, some ⟨.black, .knight⟩, some ⟨.black, .pawn⟩, some ⟨.black, .bishop⟩, some ⟨.black, .knight⟩, none, none,
   some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .queen⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩,
   some ⟨.black, .rook⟩, none, none, none, some ⟨.black, .king⟩, some ⟨.black, .bishop⟩, none, some ⟨.black, .rook⟩] .white true false true false (none)

def m26 : Move := mv 3 2 3 3

def p27 : Position :=
  snap #[
   none, none, none, some ⟨.white, .queen⟩, some ⟨.white, .king⟩, none, some ⟨.white, .knight⟩, some ⟨.white, .rook⟩,
   some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, none, some ⟨.white, .bishop⟩, none, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩,
   some ⟨.white, .knight⟩, none, none, none, none, none, none, none,
   some ⟨.white, .bishop⟩, some ⟨.white, .rook⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, none, none, none,
   none, none, none, none, none, none, none, none,
   none, none, some ⟨.black, .knight⟩, some ⟨.black, .pawn⟩, some ⟨.black, .bishop⟩, some ⟨.black, .knight⟩, none, none,
   some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .queen⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩,
   some ⟨.black, .rook⟩, none, none, none, some ⟨.black, .king⟩, some ⟨.black, .bishop⟩, none, some ⟨.black, .rook⟩] .black true false true false (none)

def m27 : Move := mv 0 7 2 7

def p28 : Position :=
  snap #[
   none, none, none, some ⟨.white, .queen⟩, some ⟨.white, .king⟩, none, some ⟨.white, .knight⟩, some ⟨.white, .rook⟩,
   some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, none, some ⟨.white, .bishop⟩, none, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩,
   some ⟨.white, .knight⟩, none, none, none, none, none, none, none,
   some ⟨.white, .bishop⟩, some ⟨.white, .rook⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, none, none, none,
   none, none, none, none, none, none, none, none,
   none, none, some ⟨.black, .knight⟩, some ⟨.black, .pawn⟩, some ⟨.black, .bishop⟩, some ⟨.black, .knight⟩, none, none,
   some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .queen⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩,
   none, none, some ⟨.black, .rook⟩, none, some ⟨.black, .king⟩, some ⟨.black, .bishop⟩, none, some ⟨.black, .rook⟩] .white true false true false (none)

def m28 : Move := mv 7 1 7 3

def p29 : Position :=
  snap #[
   none, none, none, some ⟨.white, .queen⟩, some ⟨.white, .king⟩, none, some ⟨.white, .knight⟩, some ⟨.white, .rook⟩,
   some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, none, some ⟨.white, .bishop⟩, none, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, none,
   some ⟨.white, .knight⟩, none, none, none, none, none, none, none,
   some ⟨.white, .bishop⟩, some ⟨.white, .rook⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, none, none, some ⟨.white, .pawn⟩,
   none, none, none, none, none, none, none, none,
   none, none, some ⟨.black, .knight⟩, some ⟨.black, .pawn⟩, some ⟨.black, .bishop⟩, some ⟨.black, .knight⟩, none, none,
   some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .queen⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩,
   none, none, some ⟨.black, .rook⟩, none, some ⟨.black, .king⟩, some ⟨.black, .bishop⟩, none, some ⟨.black, .rook⟩] .black true false true false (some (7,2))

def m29 : Move := mv 2 7 0 7

def p30 : Position :=
  snap #[
   none, none, none, some ⟨.white, .queen⟩, some ⟨.white, .king⟩, none, some ⟨.white, .knight⟩, some ⟨.white, .rook⟩,
   some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, none, some ⟨.white, .bishop⟩, none, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, none,
   some ⟨.white, .knight⟩, none, none, none, none, none, none, none,
   some ⟨.white, .bishop⟩, some ⟨.white, .rook⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, none, none, some ⟨.white, .pawn⟩,
   none, none, none, none, none, none, none, none,
   none, none, some ⟨.black, .knight⟩, some ⟨.black, .pawn⟩, some ⟨.black, .bishop⟩, some ⟨.black, .knight⟩, none, none,
   some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .queen⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩,
   some ⟨.black, .rook⟩, none, none, none, some ⟨.black, .king⟩, some ⟨.black, .bishop⟩, none, some ⟨.black, .rook⟩] .white true false true false (none)

def m30 : Move := mv 7 0 7 2

def p31 : Position :=
  snap #[
   none, none, none, some ⟨.white, .queen⟩, some ⟨.white, .king⟩, none, some ⟨.white, .knight⟩, none,
   some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, none, some ⟨.white, .bishop⟩, none, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, none,
   some ⟨.white, .knight⟩, none, none, none, none, none, none, some ⟨.white, .rook⟩,
   some ⟨.white, .bishop⟩, some ⟨.white, .rook⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, none, none, some ⟨.white, .pawn⟩,
   none, none, none, none, none, none, none, none,
   none, none, some ⟨.black, .knight⟩, some ⟨.black, .pawn⟩, some ⟨.black, .bishop⟩, some ⟨.black, .knight⟩, none, none,
   some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .queen⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩,
   some ⟨.black, .rook⟩, none, none, none, some ⟨.black, .king⟩, some ⟨.black, .bishop⟩, none, some ⟨.black, .rook⟩] .black false false true false (none)

def m31 : Move := mv 0 7 2 7

def p32 : Position :=
  snap #[
   none, none, none, some ⟨.white, .queen⟩, some ⟨.white, .king⟩, none, some ⟨.white, .knight⟩, none,
   some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, none, some ⟨.white, .bishop⟩, none, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, none,
   some ⟨.white, .knight⟩, none, none, none, none, none, none, some ⟨.white, .rook⟩,
   some ⟨.white, .bishop⟩, some ⟨.white, .rook⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, none, none, some ⟨.white, .pawn⟩,
   none, none, none, none, none, none, none, none,
   none, none, some ⟨.black, .knight⟩, some ⟨.black, .pawn⟩, some ⟨.black, .bishop⟩, some ⟨.black, .knight⟩, none, none,
   some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .queen⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩,
   none, none, some ⟨.black, .rook⟩, none, some ⟨.black, .king⟩, some ⟨.black, .bishop⟩, none, some ⟨.black, .rook⟩] .white false false true false (none)

def m32 : Move := mv 7 2 1 2

def p33 : Position :=
  snap #[
   none, none, none, some ⟨.white, .queen⟩, some ⟨.white, .king⟩, none, some ⟨.white, .knight⟩, none,
   some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, none, some ⟨.white, .bishop⟩, none, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, none,
   some ⟨.white, .knight⟩, some ⟨.white, .rook⟩, none, none, none, none, none, none,
   some ⟨.white, .bishop⟩, some ⟨.white, .rook⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, none, none, some ⟨.white, .pawn⟩,
   none, none, none, none, none, none, none, none,
   none, none, some ⟨.black, .knight⟩, some ⟨.black, .pawn⟩, some ⟨.black, .bishop⟩, some ⟨.black, .knight⟩, none, none,
   some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .queen⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩,
   none, none, some ⟨.black, .rook⟩, none, some ⟨.black, .king⟩, some ⟨.black, .bishop⟩, none, some ⟨.black, .rook⟩] .black false false true false (none)

def m33 : Move := mv 2 7 0 7

def p34 : Position :=
  snap #[
   none, none, none, some ⟨.white, .queen⟩, some ⟨.white, .king⟩, none, some ⟨.white, .knight⟩, none,
   some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, none, some ⟨.white, .bishop⟩, none, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, none,
   some ⟨.white, .knight⟩, some ⟨.white, .rook⟩, none, none, none, none, none, none,
   some ⟨.white, .bishop⟩, some ⟨.white, .rook⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, none, none, some ⟨.white, .pawn⟩,
   none, none, none, none, none, none, none, none,
   none, none, some ⟨.black, .knight⟩, some ⟨.black, .pawn⟩, some ⟨.black, .bishop⟩, some ⟨.black, .knight⟩, none, none,
   some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .queen⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩,
   some ⟨.black, .rook⟩, none, none, none, some ⟨.black, .king⟩, some ⟨.black, .bishop⟩, none, some ⟨.black, .rook⟩] .white false false true false (none)

def m34 : Move := mv 1 3 1 6

def p35 : Position :=
  snap #[
   none, none, none, some ⟨.white, .queen⟩, some ⟨.white, .king⟩, none, some ⟨.white, .knight⟩, none,
   some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, none, some ⟨.white, .bishop⟩, none, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, none,
   some ⟨.white, .knight⟩, some ⟨.white, .rook⟩, none, none, none, none, none, none,
   some ⟨.white, .bishop⟩, none, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, none, none, some ⟨.white, .pawn⟩,
   none, none, none, none, none, none, none, none,
   none, none, some ⟨.black, .knight⟩, some ⟨.black, .pawn⟩, some ⟨.black, .bishop⟩, some ⟨.black, .knight⟩, none, none,
   some ⟨.black, .pawn⟩, some ⟨.white, .rook⟩, some ⟨.black, .pawn⟩, some ⟨.black, .queen⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩,
   some ⟨.black, .rook⟩, none, none, none, some ⟨.black, .king⟩, some ⟨.black, .bishop⟩, none, some ⟨.black, .rook⟩] .black false false true false (none)

def m35 : Move := mv 0 7 1 7

def p36 : Position :=
  snap #[
   none, none, none, some ⟨.white, .queen⟩, some ⟨.white, .king⟩, none, some ⟨.white, .knight⟩, none,
   some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, none, some ⟨.white, .bishop⟩, none, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, none,
   some ⟨.white, .knight⟩, some ⟨.white, .rook⟩, none, none, none, none, none, none,
   some ⟨.white, .bishop⟩, none, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, none, none, some ⟨.white, .pawn⟩,
   none, none, none, none, none, none, none, none,
   none, none, some ⟨.black, .knight⟩, some ⟨.black, .pawn⟩, some ⟨.black, .bishop⟩, some ⟨.black, .knight⟩, none, none,
   some ⟨.black, .pawn⟩, some ⟨.white, .rook⟩, some ⟨.black, .pawn⟩, some ⟨.black, .queen⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩,
   none, some ⟨.black, .rook⟩, none, none, some ⟨.black, .king⟩, some ⟨.black, .bishop⟩, none, some ⟨.black, .rook⟩] .white false false true false (none)

def m36 : Move := mv 1 6 1 7

def p37 : Position :=
  snap #[
   none, none, none, some ⟨.white, .queen⟩, some ⟨.white, .king⟩, none, some ⟨.white, .knight⟩, none,
   some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, none, some ⟨.white, .bishop⟩, none, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, none,
   some ⟨.white, .knight⟩, some ⟨.white, .rook⟩, none, none, none, none, none, none,
   some ⟨.white, .bishop⟩, none, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, none, none, some ⟨.white, .pawn⟩,
   none, none, none, none, none, none, none, none,
   none, none, some ⟨.black, .knight⟩, some ⟨.black, .pawn⟩, some ⟨.black, .bishop⟩, some ⟨.black, .knight⟩, none, none,
   some ⟨.black, .pawn⟩, none, some ⟨.black, .pawn⟩, some ⟨.black, .queen⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩,
   none, some ⟨.white, .rook⟩, none, none, some ⟨.black, .king⟩, some ⟨.black, .bishop⟩, none, some ⟨.black, .rook⟩] .black false false true false (none)

def m37 : Move := mv 2 5 1 7

def p38 : Position :=
  snap #[
   none, none, none, some ⟨.white, .queen⟩, some ⟨.white, .king⟩, none, some ⟨.white, .knight⟩, none,
   some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, none, some ⟨.white, .bishop⟩, none, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, none,
   some ⟨.white, .knight⟩, some ⟨.white, .rook⟩, none, none, none, none, none, none,
   some ⟨.white, .bishop⟩, none, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, none, none, some ⟨.white, .pawn⟩,
   none, none, none, none, none, none, none, none,
   none, none, none, some ⟨.black, .pawn⟩, some ⟨.black, .bishop⟩, some ⟨.black, .knight⟩, none, none,
   some ⟨.black, .pawn⟩, none, some ⟨.black, .pawn⟩, some ⟨.black, .queen⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩,
   none, some ⟨.black, .knight⟩, none, none, some ⟨.black, .king⟩, some ⟨.black, .bishop⟩, none, some ⟨.black, .rook⟩] .white false false true false (none)

def m38 : Move := mv 1 2 1 7

def p39 : Position :=
  snap #[
   none, none, none, some ⟨.white, .queen⟩, some ⟨.white, .king⟩, none, some ⟨.white, .knight⟩, none,
   some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, none, some ⟨.white, .bishop⟩, none, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, none,
   some ⟨.white, .knight⟩, none, none, none, none, none, none, none,
   some ⟨.white, .bishop⟩, none, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, some ⟨.white, .pawn⟩, none, none, some ⟨.white, .pawn⟩,
   none, none, none, none, none, none, none, none,
   none, none, none, some ⟨.black, .pawn⟩, some ⟨.black, .bishop⟩, some ⟨.black, .knight⟩, none, none,
   some ⟨.black, .pawn⟩, none, some ⟨.black, .pawn⟩, some ⟨.black, .queen⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩, some ⟨.black, .pawn⟩,
   none, some ⟨.white, .rook⟩, none, none, some ⟨.black, .king⟩, some ⟨.black, .bishop⟩, none, some ⟨.black, .rook⟩] .black false false true false (none)

theorem initial_eq : initial.pos = p00 := by apply position_ext <;> decide

theorem step00 : play p00 m00 = p01 := by apply position_ext <;> decide
theorem legal00 : Legal p00 m00 := by decide
theorem charge00 : (landed p00 m00 ↔ (38:Nat) ∈ [4,2,0]) ∧
    (hit p00 m00 ↔ (38:Nat) ∈ [4,2,0]) := by decide

theorem step01 : play p01 m01 = p02 := by apply position_ext <;> decide
theorem legal01 : Legal p01 m01 := by decide
theorem charge01 : (landed p01 m01 ↔ (37:Nat) ∈ [4,2,0]) ∧
    (hit p01 m01 ↔ (37:Nat) ∈ [4,2,0]) := by decide

theorem step02 : play p02 m02 = p03 := by apply position_ext <;> decide
theorem legal02 : Legal p02 m02 := by decide
theorem charge02 : (landed p02 m02 ↔ (36:Nat) ∈ [4,2,0]) ∧
    (hit p02 m02 ↔ (36:Nat) ∈ [4,2,0]) := by decide

theorem step03 : play p03 m03 = p04 := by apply position_ext <;> decide
theorem legal03 : Legal p03 m03 := by decide
theorem charge03 : (landed p03 m03 ↔ (35:Nat) ∈ [4,2,0]) ∧
    (hit p03 m03 ↔ (35:Nat) ∈ [4,2,0]) := by decide

theorem step04 : play p04 m04 = p05 := by apply position_ext <;> decide
theorem legal04 : Legal p04 m04 := by decide
theorem charge04 : (landed p04 m04 ↔ (34:Nat) ∈ [4,2,0]) ∧
    (hit p04 m04 ↔ (34:Nat) ∈ [4,2,0]) := by decide

theorem step05 : play p05 m05 = p06 := by apply position_ext <;> decide
theorem legal05 : Legal p05 m05 := by decide
theorem charge05 : (landed p05 m05 ↔ (33:Nat) ∈ [4,2,0]) ∧
    (hit p05 m05 ↔ (33:Nat) ∈ [4,2,0]) := by decide

theorem step06 : play p06 m06 = p07 := by apply position_ext <;> decide
theorem legal06 : Legal p06 m06 := by decide
theorem charge06 : (landed p06 m06 ↔ (32:Nat) ∈ [4,2,0]) ∧
    (hit p06 m06 ↔ (32:Nat) ∈ [4,2,0]) := by decide

theorem step07 : play p07 m07 = p08 := by apply position_ext <;> decide
theorem legal07 : Legal p07 m07 := by decide
theorem charge07 : (landed p07 m07 ↔ (31:Nat) ∈ [4,2,0]) ∧
    (hit p07 m07 ↔ (31:Nat) ∈ [4,2,0]) := by decide

theorem step08 : play p08 m08 = p09 := by apply position_ext <;> decide
theorem legal08 : Legal p08 m08 := by decide
theorem charge08 : (landed p08 m08 ↔ (30:Nat) ∈ [4,2,0]) ∧
    (hit p08 m08 ↔ (30:Nat) ∈ [4,2,0]) := by decide

theorem step09 : play p09 m09 = p10 := by apply position_ext <;> decide
theorem legal09 : Legal p09 m09 := by decide
theorem charge09 : (landed p09 m09 ↔ (29:Nat) ∈ [4,2,0]) ∧
    (hit p09 m09 ↔ (29:Nat) ∈ [4,2,0]) := by decide

theorem step10 : play p10 m10 = p11 := by apply position_ext <;> decide
theorem legal10 : Legal p10 m10 := by decide
theorem charge10 : (landed p10 m10 ↔ (28:Nat) ∈ [4,2,0]) ∧
    (hit p10 m10 ↔ (28:Nat) ∈ [4,2,0]) := by decide

theorem step11 : play p11 m11 = p12 := by apply position_ext <;> decide
theorem legal11 : Legal p11 m11 := by decide
theorem charge11 : (landed p11 m11 ↔ (27:Nat) ∈ [4,2,0]) ∧
    (hit p11 m11 ↔ (27:Nat) ∈ [4,2,0]) := by decide

theorem step12 : play p12 m12 = p13 := by apply position_ext <;> decide
theorem legal12 : Legal p12 m12 := by decide
theorem charge12 : (landed p12 m12 ↔ (26:Nat) ∈ [4,2,0]) ∧
    (hit p12 m12 ↔ (26:Nat) ∈ [4,2,0]) := by decide

theorem step13 : play p13 m13 = p14 := by apply position_ext <;> decide
theorem legal13 : Legal p13 m13 := by decide
theorem charge13 : (landed p13 m13 ↔ (25:Nat) ∈ [4,2,0]) ∧
    (hit p13 m13 ↔ (25:Nat) ∈ [4,2,0]) := by decide

theorem step14 : play p14 m14 = p15 := by apply position_ext <;> decide
theorem legal14 : Legal p14 m14 := by decide
theorem charge14 : (landed p14 m14 ↔ (24:Nat) ∈ [4,2,0]) ∧
    (hit p14 m14 ↔ (24:Nat) ∈ [4,2,0]) := by decide

theorem step15 : play p15 m15 = p16 := by apply position_ext <;> decide
theorem legal15 : Legal p15 m15 := by decide
theorem charge15 : (landed p15 m15 ↔ (23:Nat) ∈ [4,2,0]) ∧
    (hit p15 m15 ↔ (23:Nat) ∈ [4,2,0]) := by decide

theorem step16 : play p16 m16 = p17 := by apply position_ext <;> decide
theorem legal16 : Legal p16 m16 := by decide
theorem charge16 : (landed p16 m16 ↔ (22:Nat) ∈ [4,2,0]) ∧
    (hit p16 m16 ↔ (22:Nat) ∈ [4,2,0]) := by decide

theorem step17 : play p17 m17 = p18 := by apply position_ext <;> decide
theorem legal17 : Legal p17 m17 := by decide
theorem charge17 : (landed p17 m17 ↔ (21:Nat) ∈ [4,2,0]) ∧
    (hit p17 m17 ↔ (21:Nat) ∈ [4,2,0]) := by decide

theorem step18 : play p18 m18 = p19 := by apply position_ext <;> decide
theorem legal18 : Legal p18 m18 := by decide
theorem charge18 : (landed p18 m18 ↔ (20:Nat) ∈ [4,2,0]) ∧
    (hit p18 m18 ↔ (20:Nat) ∈ [4,2,0]) := by decide

theorem step19 : play p19 m19 = p20 := by apply position_ext <;> decide
theorem legal19 : Legal p19 m19 := by decide
theorem charge19 : (landed p19 m19 ↔ (19:Nat) ∈ [4,2,0]) ∧
    (hit p19 m19 ↔ (19:Nat) ∈ [4,2,0]) := by decide

theorem step20 : play p20 m20 = p21 := by apply position_ext <;> decide
theorem legal20 : Legal p20 m20 := by decide
theorem charge20 : (landed p20 m20 ↔ (18:Nat) ∈ [4,2,0]) ∧
    (hit p20 m20 ↔ (18:Nat) ∈ [4,2,0]) := by decide

theorem step21 : play p21 m21 = p22 := by apply position_ext <;> decide
theorem legal21 : Legal p21 m21 := by decide
theorem charge21 : (landed p21 m21 ↔ (17:Nat) ∈ [4,2,0]) ∧
    (hit p21 m21 ↔ (17:Nat) ∈ [4,2,0]) := by decide

theorem step22 : play p22 m22 = p23 := by apply position_ext <;> decide
theorem legal22 : Legal p22 m22 := by decide
theorem charge22 : (landed p22 m22 ↔ (16:Nat) ∈ [4,2,0]) ∧
    (hit p22 m22 ↔ (16:Nat) ∈ [4,2,0]) := by decide

theorem step23 : play p23 m23 = p24 := by apply position_ext <;> decide
theorem legal23 : Legal p23 m23 := by decide
theorem charge23 : (landed p23 m23 ↔ (15:Nat) ∈ [4,2,0]) ∧
    (hit p23 m23 ↔ (15:Nat) ∈ [4,2,0]) := by decide

theorem step24 : play p24 m24 = p25 := by apply position_ext <;> decide
theorem legal24 : Legal p24 m24 := by decide
theorem charge24 : (landed p24 m24 ↔ (14:Nat) ∈ [4,2,0]) ∧
    (hit p24 m24 ↔ (14:Nat) ∈ [4,2,0]) := by decide

theorem step25 : play p25 m25 = p26 := by apply position_ext <;> decide
theorem legal25 : Legal p25 m25 := by decide
theorem charge25 : (landed p25 m25 ↔ (13:Nat) ∈ [4,2,0]) ∧
    (hit p25 m25 ↔ (13:Nat) ∈ [4,2,0]) := by decide

theorem step26 : play p26 m26 = p27 := by apply position_ext <;> decide
theorem legal26 : Legal p26 m26 := by decide
theorem charge26 : (landed p26 m26 ↔ (12:Nat) ∈ [4,2,0]) ∧
    (hit p26 m26 ↔ (12:Nat) ∈ [4,2,0]) := by decide

theorem step27 : play p27 m27 = p28 := by apply position_ext <;> decide
theorem legal27 : Legal p27 m27 := by decide
theorem charge27 : (landed p27 m27 ↔ (11:Nat) ∈ [4,2,0]) ∧
    (hit p27 m27 ↔ (11:Nat) ∈ [4,2,0]) := by decide

theorem step28 : play p28 m28 = p29 := by apply position_ext <;> decide
theorem legal28 : Legal p28 m28 := by decide
theorem charge28 : (landed p28 m28 ↔ (10:Nat) ∈ [4,2,0]) ∧
    (hit p28 m28 ↔ (10:Nat) ∈ [4,2,0]) := by decide

theorem step29 : play p29 m29 = p30 := by apply position_ext <;> decide
theorem legal29 : Legal p29 m29 := by decide
theorem charge29 : (landed p29 m29 ↔ (9:Nat) ∈ [4,2,0]) ∧
    (hit p29 m29 ↔ (9:Nat) ∈ [4,2,0]) := by decide

theorem step30 : play p30 m30 = p31 := by apply position_ext <;> decide
theorem legal30 : Legal p30 m30 := by decide
theorem charge30 : (landed p30 m30 ↔ (8:Nat) ∈ [4,2,0]) ∧
    (hit p30 m30 ↔ (8:Nat) ∈ [4,2,0]) := by decide

theorem step31 : play p31 m31 = p32 := by apply position_ext <;> decide
theorem legal31 : Legal p31 m31 := by decide
theorem charge31 : (landed p31 m31 ↔ (7:Nat) ∈ [4,2,0]) ∧
    (hit p31 m31 ↔ (7:Nat) ∈ [4,2,0]) := by decide

theorem step32 : play p32 m32 = p33 := by apply position_ext <;> decide
theorem legal32 : Legal p32 m32 := by decide
theorem charge32 : (landed p32 m32 ↔ (6:Nat) ∈ [4,2,0]) ∧
    (hit p32 m32 ↔ (6:Nat) ∈ [4,2,0]) := by decide

theorem step33 : play p33 m33 = p34 := by apply position_ext <;> decide
theorem legal33 : Legal p33 m33 := by decide
theorem charge33 : (landed p33 m33 ↔ (5:Nat) ∈ [4,2,0]) ∧
    (hit p33 m33 ↔ (5:Nat) ∈ [4,2,0]) := by decide

theorem step34 : play p34 m34 = p35 := by apply position_ext <;> decide
theorem legal34 : Legal p34 m34 := by decide
theorem charge34 : (landed p34 m34 ↔ (4:Nat) ∈ [4,2,0]) ∧
    (hit p34 m34 ↔ (4:Nat) ∈ [4,2,0]) := by decide

theorem step35 : play p35 m35 = p36 := by apply position_ext <;> decide
theorem legal35 : Legal p35 m35 := by decide
theorem charge35 : (landed p35 m35 ↔ (3:Nat) ∈ [4,2,0]) ∧
    (hit p35 m35 ↔ (3:Nat) ∈ [4,2,0]) := by decide

theorem step36 : play p36 m36 = p37 := by apply position_ext <;> decide
theorem legal36 : Legal p36 m36 := by decide
theorem charge36 : (landed p36 m36 ↔ (2:Nat) ∈ [4,2,0]) ∧
    (hit p36 m36 ↔ (2:Nat) ∈ [4,2,0]) := by decide

theorem step37 : play p37 m37 = p38 := by apply position_ext <;> decide
theorem legal37 : Legal p37 m37 := by decide
theorem charge37 : (landed p37 m37 ↔ (1:Nat) ∈ [4,2,0]) ∧
    (hit p37 m37 ↔ (1:Nat) ∈ [4,2,0]) := by decide

theorem step38 : play p38 m38 = p39 := by apply position_ext <;> decide
theorem legal38 : Legal p38 m38 := by decide
theorem charge38 : (landed p38 m38 ↔ (0:Nat) ∈ [4,2,0]) ∧
    (hit p38 m38 ↔ (0:Nat) ∈ [4,2,0]) := by decide

def moves : List Move := [m00,m01,m02,m03,m04,m05,m06,m07,m08,m09,m10,m11,m12,m13,m14,m15,m16,m17,m18,m19,m20,m21,m22,m23,m24,m25,m26,m27,m28,m29,m30,m31,m32,m33,m34,m35,m36,m37,m38]

def positions : List Position := [p00,p01,p02,p03,p04,p05,p06,p07,p08,p09,p10,p11,p12,p13,p14,p15,p16,p17,p18,p19,p20,p21,p22,p23,p24,p25,p26,p27,p28,p29,p30,p31,p32,p33,p34,p35,p36,p37,p38]

def key (p : Position) : Color × List (Option Piece) :=
  (p.turn, ([(2,7),(4,2),(2,0),(1,2),(1,3),(7,1),(3,6),(1,7),(0,0),(1,0)] : List Square).map p.board)
theorem key_same {p q : Position} (h : Same p q) : key p = key q := by simp only [key,h.1,h.2.1]
theorem distinct : (positions.map key).Nodup := by decide
theorem final_check : InCheck p39.board p39.turn := by decide
#print axioms initial_eq
#print axioms legal38
#print axioms distinct
end ChessB7Counterexample
