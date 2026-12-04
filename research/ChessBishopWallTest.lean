import ChessBishopWall

namespace ChessBishopWallTest
open OMA.S_wp_first_move_advantage_in_chess ChessPawnWall ChessBishopWall ChessBishopDraw

private instance (s : Square) (pc : Piece) : Decidable (Mobile s pc) := by
  unfold Mobile home shade chain
  cases pc.color <;> infer_instance

def fits (b : Board) (s : Square) : Bool :=
  (match terrain s with | none => true | some pc => decide (b s = some pc)) &&
  (match b s with | none => true | some pc => decide (terrain s = some pc ∨ Mobile s pc))

def check (b : Board) := ChessExecutable.squares.all (fits b)

theorem check_spec (b : Board) : check b = true ↔ Closed b := by
  have covers : ∀ s : Square, s ∈ ChessExecutable.squares := by decide
  constructor
  · intro test
    have localTest (s : Square) := List.all_eq_true.mp test s (covers s)
    constructor
    · intro s pc hs
      have h := (Bool.and_eq_true_iff.mp (localTest s)).1
      simpa [fits,hs] using h
    · intro s pc hs
      have h := (Bool.and_eq_true_iff.mp (localTest s)).2
      simpa [fits,hs] using h
  · intro closed
    apply List.all_eq_true.mpr
    intro s _
    apply Bool.and_eq_true_iff.mpr
    constructor
    · cases hs : terrain s with
      | none => rfl
      | some pc => simpa [fits,hs] using closed.1 _ _ hs
    · cases hs : b s with
      | none => rfl
      | some pc => simpa [fits,hs] using closed.2 _ _ hs

def certified (p : Position) := check p.board && decide (p.enPassant = none)

theorem certified_dead {p : Position} (h : certified p = true) : Dead p := by
  obtain ⟨closed,ep⟩ := Bool.and_eq_true_iff.mp h
  exact dead ((check_spec _).mp closed) (of_decide_eq_true ep)

def bishopBoard (w b x y : Square) : Board := fun s =>
  if s = w then some ⟨.white,.king⟩ else if s = b then some ⟨.black,.king⟩
  else if s = x then some ⟨.white,.bishop⟩ else if s = y then some ⟨.black,.bishop⟩ else terrain s

def sample : Position := ⟨bishopBoard (4,0) (4,7) (5,0) (5,7),.white,fun _ => false,fun _ => false,none⟩
theorem twenty : ChessCaptureHistory.material sample.board = 20 := by decide
theorem sample_dead : Dead sample := certified_dead (by decide)

#print axioms check_spec
#print axioms sample_dead
end ChessBishopWallTest
