import Thirty

/-! Legal continuations mating exactly on capture five. Adapted from
ChessThreeCaptures/lean/Fourth.lean, credit @ipt01titus. Correspondence
to the fixed policy is checked separately by fifth.py. -/
namespace FourCapture.Fifth
open OMA.S_wp_first_move_advantage_in_chess ChessMoveDecisions ChessExecutable
open ChessReachableHistory FirstCapture

abbrev mv (f r g s : Fin 8) : Move := ⟨(f,r),(g,s),none⟩

def moves : Color → List Move
  | .white =>
    [mv 1 0 2 2, mv 6 7 5 5, mv 3 1 3 2, mv 5 5 7 4,
     mv 2 0 4 2, mv 7 4 5 3, mv 3 0 2 0, mv 5 3 7 2,
     mv 6 0 5 2, mv 4 6 4 4, mv 7 0 6 0, mv 3 7 6 4,
     mv 6 0 7 0, mv 6 4 5 3, mv 7 0 6 0, mv 0 6 0 4,
     mv 6 0 7 0, mv 0 7 0 5, mv 7 0 6 0, mv 0 5 5 5,
     mv 6 0 7 0, mv 6 6 6 4, mv 7 0 6 0, mv 6 4 6 3,
     mv 6 0 7 0, mv 1 7 0 5, mv 7 0 6 0, mv 0 5 2 4,
     mv 6 0 7 0, mv 2 4 4 3, mv 7 0 6 0, mv 7 2 6 0,
     mv 5 2 6 0, mv 4 3 3 1, mv 2 0 3 1, mv 6 3 6 2,
     mv 5 1 6 2, mv 5 3 5 0]
  | .black =>
    [mv 0 1 0 2, mv 1 7 2 5, mv 6 0 5 2, mv 3 6 3 5,
     mv 5 2 7 3, mv 2 7 4 5, mv 7 3 5 4, mv 3 7 2 7,
     mv 5 4 7 5, mv 6 7 5 5, mv 4 1 4 3, mv 7 7 6 7,
     mv 3 0 6 3, mv 6 7 7 7, mv 6 3 5 4, mv 7 7 6 7,
     mv 0 2 0 3, mv 6 7 7 7, mv 0 0 0 2, mv 7 7 6 7,
     mv 0 2 5 2, mv 6 7 7 7, mv 6 1 6 3, mv 7 7 6 7,
     mv 6 3 6 4, mv 6 7 7 7, mv 1 0 0 2, mv 7 7 6 7,
     mv 0 2 2 3, mv 6 7 7 7, mv 2 3 4 4, mv 7 7 6 7,
     mv 7 5 6 7, mv 5 5 6 7, mv 4 4 3 6, mv 2 7 3 6,
     mv 6 4 6 5, mv 5 6 6 5, mv 5 4 5 7]

def finish (d : Color) := (moves d).foldl Game.next initial

def key (d : Color) (p : Position) : Color × List (Option Piece) :=
  (p.turn, ([(6,0),(5,5),(5,3),(6,3),(0,5),(2,0),(2,4),(1,0),(4,4)] : List Square).map
    (fun s => p.board (s.1, if d = .white then s.2 else 7-s.2)))

theorem key_same (d : Color) {p q : Position} (h : Same p q) : key d p = key d q := by
  simp only [key,h.1,h.2.1]

def replay (d : Color) (g : Game) : List Move → Prop
  | [] => True
  | m::ms => Legal g.pos m ∧ (capture g.pos m ↔ ms.length ∈ [6,5,3,1,0]) ∧ replay d (g.next m) ms

def test (d : Color) (g : Game) : (l : List Move) → Decidable (replay d g l)
  | [] => by rw [replay]; infer_instance
  | m::ms => by
    rw [replay]
    letI := test d (g.next m) ms
    infer_instance

instance (d : Color) : Decidable (replay d initial (moves d)) := test d initial (moves d)


end FourCapture.Fifth
