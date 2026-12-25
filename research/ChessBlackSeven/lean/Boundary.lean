import History
import ChessHistorySearch

/-! What the rule does and why its material assumption has a deadline. -/
namespace BlackBishop.Examples
open OMA.S_wp_first_move_advantage_in_chess ChessMoveDecisions ChessExecutable

-- Partial board from the independent replay. Two synthetic completions
-- have different unique replies. No reachability is asserted for them.
def diagram (a c : Bool) : Position where
  turn := .black
  castleShort := fun _ => false
  castleLong := fun _ => false
  enPassant := none
  board := fun s =>
    if s = (4,7) then some ⟨.black,.king⟩
    else if s = (5,7) then some ⟨.black,.bishop⟩
    else if s = (7,7) then some ⟨.black,.rook⟩
    else if s = (3,6) then some ⟨.white,.queen⟩
    else if s ∈ ([(1,6),(2,6),(4,6),(7,6),(0,5),(3,5),(5,5),(4,4)] : List Square)
      then some ⟨.black,.pawn⟩
    else if s = (4,0) then some ⟨.white,.king⟩
    else if (a = true ∧ s = (0,3)) ∨ (c = true ∧ s = (2,3))
      then some ⟨.white,.bishop⟩
    else none

def sole (p : Position) (f : Fin 8) :=
  InCheck p.board .black ∧ Legal p (step (4,7) f) ∧
  ∀ m, Legal p m → m.src = (4,7) ∧ m.dst = (f,6) ∧ m.promotion = none

set_option maxHeartbeats 16000000
set_option maxRecDepth 65536

theorem a4 : sole (diagram true false) 5 := by unfold sole; decide +kernel
theorem c4 : sole (diagram false true) 3 := by unfold sole; decide +kernel
theorem both : Checkmate (diagram true true) := by decide +kernel

abbrev mv (f r g s : Fin 8) : Move := ⟨(f,r),(g,s),none⟩
def moves : List Move :=
  [mv 7 1 7 3,mv 1 7 2 5,mv 7 0 7 2,mv 3 6 3 5,mv 7 2 4 2,mv 2 7 4 5,
   mv 4 2 4 5,mv 5 6 4 5,mv 7 3 7 4,mv 6 6 6 5,mv 7 4 6 5,mv 3 7 3 6,
   mv 6 5 6 6,mv 6 7 5 5,⟨(6,6),(6,7),some .bishop⟩,mv 4 5 4 4,mv 6 7 2 3]

def Replay (n : Nat) (p : Position) : List Move → Prop
  | [] => n = 5 ∧ p.board (2,3) = some ⟨.white,.bishop⟩ ∧
      p.board (5,0) = some ⟨.white,.bishop⟩
  | m::ms => Legal p m ∧ FirstOK n p m ∧ Replay (count n p m) (play p m) ms

def test (n : Nat) (p : Position) : (l : List Move) → Decidable (Replay n p l)
  | [] => by rw [Replay]; infer_instance
  | m::ms => by
    rw [Replay]
    letI := test (count n p m) (play p m) ms
    unfold FirstOK
    infer_instance

instance : Decidable (Replay 0 initial.pos moves) := test 0 initial.pos moves
theorem example_line : Replay 0 initial.pos moves := by decide +kernel

theorem boundary : ∃ p, Route 5 p ∧ ¬ Reserves p.board := by
  have aux : ∀ (ms : List Move) (n : Nat) (p : Position),
      Route n p → Replay n p ms → ∃ q, Route 5 q ∧ ¬ Reserves q.board := by
    intro ms
    induction ms with
    | nil =>
      intro n p r h
      rw [Replay] at h
      obtain ⟨rfl,a,b⟩ := h
      refine ⟨p,r,fun res => ?_⟩
      have e := res.2 (2,3) (5,0) (by simp [Low]) (by simp [Low])
        (by simp [Light]) (by simp [Light]) a b
      exact (by decide : (2,3) ≠ ((5,0) : Square)) e
    | cons m ms ih =>
      intro n p r h
      rw [Replay] at h
      exact ih _ _ (.next m r h.1 h.2.1) h.2.2
  exact aux moves 0 _ .start example_line

#print axioms a4
#print axioms c4
#print axioms both
#print axioms example_line
#print axioms boundary
end BlackBishop.Examples
