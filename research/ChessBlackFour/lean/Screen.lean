import SearchBridge
import DFile

/-! The two knights are deployed in the opposite order to the older proof.
The extra information below prevents a second, independent attack. -/
namespace BlackFour
open OMA.S_wp_first_move_advantage_in_chess FirstCapture TwoCapture
open ChessMoveDecisions ChessExecutable

/-- Cannot be the second attacker on the specified weak squares. -/
def Far (a : Square) : Kind → Prop
  | .king => a = (4,0)
  | .knight => a.2.val ≤ 2
  | .bishop => a = (2,0) ∨ a = (5,0)
  | .queen => a = (3,0) ∨ a = (3,2)
  | .rook => a = (0,0) ∨ a = (7,0)
  | .pawn => a.2.val ≤ 3 ∨ (a.2.val = 4 ∧ (a.1 = 3 ∨ a.1 = 7))

/-- Cannot be the first attacker on any problematic capture square. -/
def Cold (b : Board) (a : Square) : Kind → Prop
  | .king => a = (4,0)
  | .knight => a.2.val ≤ 2
  | .bishop => (a = (2,0) ∧ b (3,1) ≠ none) ∨ a = (5,0)
  | .queen => a = (3,0)
  | .rook => a = (0,0) ∨ (a = (7,0) ∧ b (7,1) ≠ none)
  | .pawn => a.2.val ≤ 3

instance (a : Square) (k : Kind) : Decidable (Far a k) := by
  cases k <;> simp only [Far] <;> infer_instance
instance (b : Board) (a : Square) (k : Kind) : Decidable (Cold b a k) := by
  cases k <;> simp only [Cold] <;> infer_instance

def Other (b : Board) (x a : Square) : Prop :=
  match b a with
  | none => True
  | some pc => pc.color = .white → a ≠ x → Cold b a pc.kind

instance (b : Board) (x a : Square) : Decidable (Other b x a) := by
  unfold Other; cases b a <;> infer_instance

def Guard (b : Board) (x : Square) : Prop :=
  match b x with
  | none => True
  | some pc => pc.color = .white → ¬ Far x pc.kind → ∀ a, Other b x a

instance (b : Board) (x : Square) : Decidable (Guard b x) := by
  unfold Guard; cases b x <;> infer_instance

def Screen (p : Position) := StartPos .black p ∧ Strong .black p ∧ ∀ x, Guard p.board x

instance (p : Position) : Decidable (Screen p) := by unfold Screen; infer_instance

def stage (p : Position) := ∀ n, Legal p n →
    Legal (play p n) (first .black) ∧ Screen (play (play p n) (first .black))
instance (p : Position) : Decidable (stage p) := by unfold stage; infer_instance

def group (i : Fin 8) :=
    ∀ m, Legal initial.pos m → m.src.1 = i →
      Legal (play initial.pos m) (toC .black) ∧
        stage (play (play initial.pos m) (toC .black))
instance (i : Fin 8) : Decidable (group i) := by unfold group; infer_instance
end BlackFour
