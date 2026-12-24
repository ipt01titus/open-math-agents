import ChessHistorySearch

/-!
Sharpness of the fixed knight shuttle. These two concrete games reach check
without a capture. There is only one reply and the next move mates.
Credit: @ipt01titus.
-/
namespace ChessShuttle
open OMA.S_wp_first_move_advantage_in_chess ChessMoveDecisions ChessExecutable
open ChessReachableHistory

abbrev mv (f r g s : Fin 8) : Move := ⟨(f,r),(g,s),none⟩

/-- Prefix through the knight check. The argument is the defending colour. -/
def path : Color → List Move
  | .white =>
    [mv 6 0 7 2, mv 2 6 2 4, mv 1 0 0 2, mv 3 7 0 4,
     mv 0 2 1 0, mv 0 4 1 3, mv 1 0 0 2, mv 1 3 1 2,
     mv 0 2 1 0, mv 3 6 3 5, mv 1 0 0 2, mv 2 7 3 6,
     mv 0 2 1 0, mv 3 6 0 3, mv 1 0 0 2, mv 7 6 7 4,
     mv 0 2 1 0, mv 7 7 7 5, mv 1 0 0 2, mv 7 5 4 5,
     mv 0 2 1 0, mv 4 5 4 2, mv 1 0 0 2, mv 1 7 3 6,
     mv 0 2 1 0, mv 3 6 4 4, mv 1 0 0 2, mv 4 4 3 2]
  | .black =>
    [mv 2 1 2 3, mv 6 7 7 5, mv 3 0 0 3, mv 1 7 0 5,
     mv 0 3 1 4, mv 0 5 1 7, mv 1 4 1 5, mv 1 7 0 5,
     mv 3 1 3 2, mv 0 5 1 7, mv 2 0 3 1, mv 1 7 0 5,
     mv 3 1 0 4, mv 0 5 1 7, mv 7 1 7 3, mv 1 7 0 5,
     mv 7 0 7 2, mv 0 5 1 7, mv 7 2 4 2, mv 1 7 0 5,
     mv 4 2 4 5, mv 0 5 1 7, mv 1 0 3 1, mv 1 7 0 5,
     mv 3 1 4 3, mv 0 5 1 7, mv 4 3 3 5]

def reply : Color → Move
  | .white => mv 2 1 3 2
  | .black => mv 2 6 3 5

def finish : Color → Move
  | .white => mv 1 2 3 0
  | .black => mv 1 5 3 7

def atCheck (d : Color) : Game := (path d).foldl Game.next initial
def atMateInOne (d : Color) : Game := (atCheck d).next (reply d)
def atMate (d : Color) : Game := (atMateInOne d).next (finish d)

def Captures (p : Position) (m : Move) : Prop :=
  p.board m.dst ≠ none ∨ (p.board m.src = some ⟨p.turn,.pawn⟩ ∧ m.src.1 ≠ m.dst.1)
instance (p : Position) (m : Move) : Decidable (Captures p m) := by
  unfold Captures
  infer_instance

def Quiet (d : Color) (g : Game) : List Move → Prop
  | [] => True
  | m::ms => Legal g.pos m ∧ ¬ Captures g.pos m ∧
    ¬ InCheck g.pos.board d ∧ Quiet d (g.next m) ms

def checkQuiet (d : Color) (g : Game) : (l : List Move) → Decidable (Quiet d g l)
  | [] => by rw [Quiet]; infer_instance
  | m::ms => by
    rw [Quiet]
    letI := checkQuiet d (g.next m) ms
    infer_instance

def Forced (d : Color) : Prop :=
  (atCheck d).pos.turn = d ∧ InCheck (atCheck d).pos.board d ∧
  Legal (atCheck d).pos (reply d) ∧ Captures (atCheck d).pos (reply d) ∧
  (∀ m, Legal (atCheck d).pos m →
    m.src = (reply d).src ∧ m.dst = (reply d).dst ∧ m.promotion = (reply d).promotion) ∧
  Legal (atMateInOne d).pos (finish d) ∧ Captures (atMateInOne d).pos (finish d) ∧
  (atMate d).pos.turn = d ∧ Checkmate (atMate d).pos

instance (d : Color) : Decidable (Forced d) := by
  unfold Forced
  infer_instance

set_option maxHeartbeats 12000000
set_option maxRecDepth 65536

instance (d : Color) : Decidable (Quiet d initial (path d)) := checkQuiet d initial (path d)

theorem prefix_ok (d : Color) : Quiet d initial (path d) := by
  cases d <;> decide +kernel

theorem forced (d : Color) : Forced d := by
  cases d <;> decide +kernel

theorem unique (d : Color) (m : Move) : Legal (atCheck d).pos m ↔ m = reply d := by
  constructor
  · intro hm
    obtain ⟨s,t,u⟩ := (forced d).2.2.2.2.1 m hm
    cases m
    simp only at s t u
    rw [s,t,u]
  · rintro rfl
    exact (forced d).2.2.1

#print axioms prefix_ok
#print axioms forced
#print axioms unique
end ChessShuttle
