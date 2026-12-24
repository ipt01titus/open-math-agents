import ForcedOwn
/-! Full lines up to the forced recapture. -/
namespace OwnCaptures.Forced
open OMA.S_wp_first_move_advantage_in_chess ChessMoveDecisions ChessExecutable
open ChessReachableHistory FirstCapture ChessBoundedSearch

abbrev mv (f r g s : Fin 8) : Move := ⟨(f,r),(g,s),none⟩

def prefixMoves : Color → List Move
  | .black =>
    [mv 4 1 4 3, mv 2 6 2 4, mv 0 1 0 3, mv 3 7 0 4,
     mv 1 1 1 2, mv 0 4 0 3, mv 3 0 7 4, mv 0 3 1 2,
     mv 7 4 4 1, mv 1 2 2 1, mv 0 0 0 3, mv 2 1 4 3,
     mv 0 3 1 3, mv 4 3 6 1, mv 7 1 7 2, mv 6 1 7 0,
     mv 6 0 5 2, mv 7 0 7 2, mv 5 0 6 1, mv 7 2 6 1,
     mv 1 3 6 3, mv 6 1 6 3, mv 3 1 3 2, mv 6 3 6 0,
     mv 4 0 3 1, mv 6 0 5 1, mv 3 1 2 1, mv 5 1 6 2,
     mv 2 0 3 1, mv 6 2 3 5, mv 3 1 1 3, mv 2 4 1 3,
     mv 1 0 2 2, mv 1 3 2 2, mv 4 1 4 2, mv 4 6 4 4,
     mv 5 2 4 4, mv 5 7 4 6, mv 4 4 6 3, mv 5 6 5 4,
     mv 4 2 4 0, mv 6 7 5 5, mv 4 0 1 0, mv 4 7 6 7,
     mv 6 3 7 1, mv 5 5 6 3, mv 7 1 6 3, mv 3 5 3 2,
     mv 2 1 3 2, mv 6 7 7 7, mv 6 3 7 5, mv 3 6 3 5,
     mv 1 0 1 2, mv 0 6 0 5, mv 1 2 6 7]
  | .white =>
    [mv 2 1 2 2, mv 4 6 4 4, mv 2 2 2 3, mv 0 6 0 4,
     mv 3 0 0 3, mv 1 6 1 5, mv 0 3 0 4, mv 3 7 7 3,
     mv 0 4 1 5, mv 7 3 4 6, mv 1 5 2 6, mv 0 7 0 4,
     mv 2 6 4 4, mv 0 4 1 4, mv 4 4 6 6, mv 7 6 7 5,
     mv 6 6 7 7, mv 6 7 5 5, mv 7 7 7 5, mv 5 7 6 6,
     mv 7 5 6 6, mv 1 4 6 4, mv 6 6 6 4, mv 3 6 3 5,
     mv 6 4 6 7, mv 4 7 3 6, mv 6 7 5 6, mv 3 6 2 6,
     mv 5 6 6 5, mv 2 7 3 6, mv 6 5 3 2, mv 3 6 1 4,
     mv 2 3 1 4, mv 1 7 2 5, mv 1 4 2 5, mv 4 6 4 5,
     mv 4 1 4 3, mv 5 5 4 3, mv 5 0 4 1, mv 4 3 6 4,
     mv 5 1 5 3, mv 4 5 4 7, mv 6 0 5 2, mv 4 7 1 7,
     mv 4 0 6 0, mv 6 4 7 6, mv 5 2 6 4, mv 7 6 6 4,
     mv 3 2 3 5, mv 2 6 3 5, mv 6 0 7 0, mv 6 4 7 2,
     mv 3 1 3 2, mv 1 7 1 5, mv 0 1 0 2, mv 1 5 6 0]
def endpoint (d : Color) := (prefixMoves d).foldl Game.next initial

def trace (d : Color) (g : Game) (n : Nat) : List Move → Prop
  | [] => n = 13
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
  (p.turn, ([(2, 1),(1, 0),(5, 2),(6, 3),(1, 2),(1, 3),(0, 3),(6, 1),(4, 0),(4, 1),(2, 0),(5, 5)] : List Square).map
    (fun s => p.board (s.1, if d = .black then s.2 else 7-s.2)))

theorem key_same (d : Color) {p q : Position} (h : Same p q) : key d p = key d q := by
  simp only [key,h.1,h.2.1]


def agrees (p q : Position) : Prop :=
  p.turn = q.turn ∧ p.enPassant = q.enPassant ∧
  p.castleShort .white = q.castleShort .white ∧ p.castleShort .black = q.castleShort .black ∧
  p.castleLong .white = q.castleLong .white ∧ p.castleLong .black = q.castleLong .black ∧
  (∀ s, p.board s = q.board s)

instance (p q : Position) : Decidable (agrees p q) := by
  unfold agrees
  infer_instance

theorem agree_eq {p q : Position} (h : agrees p q) : p = q := by
  obtain ⟨turn,ep,sw,sb,lw,lb,board⟩ := h
  have short : ∀ c, p.castleShort c = q.castleShort c := by rintro (_|_) <;> assumption
  have long : ∀ c, p.castleLong c = q.castleLong c := by rintro (_|_) <;> assumption
  cases p
  cases q
  simp only [Position.mk.injEq]
  exact ⟨funext board,turn,funext short,funext long,ep⟩

def distinct (d : Color) :=
  let z := (endpoint d).next (takeQueen d)
  ((z.pos :: z.earlier).map (key d)).Nodup

instance (d : Color) : Decidable (distinct d) := by
  unfold distinct
  infer_instance

end OwnCaptures.Forced
