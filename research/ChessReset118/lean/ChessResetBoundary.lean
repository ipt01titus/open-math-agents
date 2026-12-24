import ChessResetRace

/-! Legal lines demonstrating the strict ten-reset cutoff can be immediately
followed by mate. These are cooperative lines. Credit: @ipt01titus. -/
namespace ChessResetBoundary
open OMA.S_wp_first_move_advantage_in_chess ChessResetBlocks ChessResetRace
open ChessExecutable ChessMoveDecisions

def line (d : Color) (p : Position) (n : Nat) : List Move → Prop
  | [] => n = 0
  | m::ms => Legal p m ∧ (p.turn = d → Reset p m) ∧
    (if Reset p m then 0 < n ∧ line d (play p m) (n-1) ms
     else line d (play p m) n ms)

def test (d : Color) (p : Position) (n : Nat) :
    (ms : List Move) → Decidable (line d p n ms)
  | [] => by rw [line]; infer_instance
  | m::ms => by
    rw [line]
    letI := test d (play p m) (n-1) ms
    letI := test d (play p m) n ms
    infer_instance

abbrev mv (f r g s : Fin 8) : Move := ⟨(f,r),(g,s),none⟩
def firstSix : List Move :=
  [mv 0 1 0 2,mv 0 6 0 5,mv 1 1 1 2,mv 1 6 1 5,mv 2 1 2 2,mv 2 6 2 5]
def before : Color → List Move
  | .white => firstSix ++ [mv 7 1 7 2,mv 0 7 0 6,mv 5 1 5 2,mv 4 6 4 4,mv 6 1 6 3]
  | .black => firstSix ++ [mv 7 1 7 2,mv 5 6 5 5,mv 4 1 4 3,mv 6 6 6 4]
def finish : Color → Move
  | .white => mv 3 7 7 3
  | .black => mv 3 0 7 4

def position (d : Color) : Position := (before d).foldl play initial.pos
def Evidence (d : Color) :=
  line d initial.pos 10 (before d) ∧
  (position d).turn ≠ d ∧ Legal (position d) (finish d) ∧ ¬ Reset (position d) (finish d) ∧
    Checkmate (play (position d) (finish d))

instance (d : Color) : Decidable (Evidence d) := by
  unfold Evidence
  letI := test d initial.pos 10 (before d)
  infer_instance

set_option maxHeartbeats 8000000
set_option maxRecDepth 65536

theorem evidence (d : Color) : Evidence d := by
  cases d <;> decide +kernel

theorem fails (d : Color) :
    line d initial.pos 10 (before d) ∧ EndOK d (position d) ∧
    ∀ S : Position → Prop, ¬ Block d S 100 (position d) := by
  obtain ⟨steps, t, l, quiet, mate⟩ := evidence d
  refine ⟨steps,fun e => (t e).elim,fun S h => ?_⟩
  rw [Block,if_neg t] at h
  have e := h.2 ⟨_,l⟩ _ l
  rw [Edge,if_neg quiet,Block] at e
  have turn : (play (position d) (finish d)).turn = d := by
    change (position d).turn.other = d
    revert t; cases d <;> decide
  exact e.1 turn mate

#print axioms fails
end ChessResetBoundary
