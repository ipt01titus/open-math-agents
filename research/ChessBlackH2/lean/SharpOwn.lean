import OwnCaptures

/-!
Sharpness of the uniform terminal test after the defender's fifteenth
capture. For either colour, a cooperative game can still lose immediately
after that colour's fourteenth capture. This says nothing about whether
the opponent can force the game to follow these lines.

The proof of liveness by distinct partial boards follows the method and
lemmas of ChessFirstCapture/lean/LineLive.lean, with new games and keys.
-/
namespace OwnCaptures.Sharp
open OMA.S_wp_first_move_advantage_in_chess ChessMoveDecisions ChessExecutable
open ChessReachableHistory FirstCapture ChessBoundedSearch

abbrev mv (f r g s : Fin 8) : Move := ⟨(f,r),(g,s),none⟩

def prefixMoves : Color → List Move
  | .black =>
    [mv 4 1 4 3, mv 2 6 2 4, mv 0 1 0 3, mv 3 7 0 4,
     mv 1 1 1 2, mv 0 4 0 3, mv 3 0 7 4, mv 0 3 1 2,
     mv 7 4 4 1, mv 1 2 2 1, mv 0 0 0 3, mv 2 1 4 3,
     mv 0 3 1 3, mv 4 3 6 1, mv 7 1 7 2, mv 6 1 7 0,
     mv 1 3 4 3, mv 7 0 6 0, mv 2 0 1 1, mv 6 0 5 1,
     mv 4 0 3 0, mv 5 6 5 5, mv 1 1 3 3, mv 5 1 3 3,
     mv 1 0 2 2, mv 3 3 4 3, mv 2 2 1 0, mv 6 6 6 4,
     mv 7 2 7 3, mv 4 3 7 3, mv 5 0 7 2, mv 7 3 7 2,
     mv 1 0 0 2, mv 7 2 0 2, mv 3 1 3 2, mv 0 2 0 4,
     mv 3 2 3 3, mv 0 4 3 7, mv 3 0 3 1, mv 2 4 3 3]
  | .white =>
    [mv 2 1 2 2, mv 4 6 4 4, mv 2 2 2 3, mv 0 6 0 4,
     mv 3 0 0 3, mv 1 6 1 5, mv 0 3 0 4, mv 3 7 7 3,
     mv 0 4 1 5, mv 7 3 4 6, mv 1 5 2 6, mv 0 7 0 4,
     mv 2 6 4 4, mv 0 4 1 4, mv 4 4 6 6, mv 7 6 7 5,
     mv 6 6 7 7, mv 1 4 4 4, mv 7 7 6 7, mv 2 7 1 6,
     mv 6 7 5 6, mv 4 7 3 7, mv 5 1 5 2, mv 1 6 3 4,
     mv 5 6 3 4, mv 1 7 2 5, mv 3 4 4 4, mv 2 5 1 7,
     mv 6 1 6 3, mv 7 5 7 4, mv 4 4 7 4, mv 5 7 7 5,
     mv 7 4 7 5, mv 1 7 0 5, mv 7 5 0 5, mv 3 6 3 5,
     mv 0 5 0 3, mv 3 5 3 4, mv 0 3 3 0, mv 3 7 3 6,
     mv 2 3 3 4]

def finish : Color → Move
  | .black => mv 4 1 7 4
  | .white => mv 4 6 7 3

def endpoint (d : Color) := (prefixMoves d).foldl Game.next initial

def trace (d : Color) (g : Game) (n : Nat) : List Move → Prop
  | [] => n = 14 ∧ g.pos.turn = d.other ∧ Legal g.pos (finish d) ∧
    Checkmate (g.next (finish d)).pos
  | m::ms => Legal g.pos m ∧ trace d (g.next m)
      (if g.pos.turn = d ∧ capture g.pos m then n+1 else n) ms

instance decideTrace (d : Color) (g : Game) (n : Nat) :
    (l : List Move) → Decidable (trace d g n l)
  | [] => by rw [trace]; infer_instance
  | m::ms => by
    rw [trace]
    letI := decideTrace d (g.next m) (if g.pos.turn = d ∧ capture g.pos m then n+1 else n) ms
    infer_instance

def key (d : Color) (p : Position) : Color × List (Option Piece) :=
  (p.turn, ([(4,3),(3,0),(1,0),(1,1),(0,2),(0,3),(7,2),(2,1),(3,2)] : List Square).map
    (fun s => p.board (s.1, if d = .black then s.2 else 7-s.2)))

theorem key_same (d : Color) {p q : Position} (h : Same p q) : key d p = key d q := by
  simp only [key,h.1,h.2.1]

set_option maxHeartbeats 24000000
set_option maxRecDepth 65536

theorem checkedBlack : trace .black initial 0 (prefixMoves .black) := by
  decide +kernel
#print axioms checkedBlack
end OwnCaptures.Sharp
