import ChessReservedWall
import ChessControlledWallCheck
namespace ChessReservedWallCheck
open OMA.S_wp_first_move_advantage_in_chess ChessReservedWall ChessPawnWall ChessBishopDraw

set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

private instance (s : Square) (pc : Piece) : Decidable (Mobile s pc) := by
  unfold Mobile ChessReservedWall.home deep ChessPawnWall.home chain shade
  cases pc.color <;> infer_instance
private instance (c : Color) (s : Square) : Decidable (deep c s) := by unfold deep ChessPawnWall.home; cases c <;> infer_instance

private instance (c : Color) (s : Square) (pc : Piece) : Decidable (Reserved c s pc) := by
  unfold Reserved deep ChessPawnWall.home
  cases pc.color <;> infer_instance

def fits (c : Color) (b : Board) (s : Square) : Bool :=
  (match terrain s with | none => true | some pc => decide (b s = some pc)) &&
  (match b s with
    | none => true
    | some pc => decide (terrain s = some pc ∨ Mobile s pc ∨ Reserved c s pc) && decide (pc.color = c → pc.kind ≠ .pawn → deep c s))
def check (c : Color) (b : Board) := ChessExecutable.squares.all (fits c b)

theorem check_spec (c : Color) (b : Board) : check c b = true ↔ Closed c b := by
  have covers : ∀ s : Square, s ∈ ChessExecutable.squares := by decide
  constructor
  · intro test
    have localTest (s : Square) := Bool.and_eq_true_iff.mp (List.all_eq_true.mp test s (covers s))
    constructor
    · intro s pc hs
      simpa [fits,hs] using (localTest s).1
    · constructor
      · intro s pc hs
        have h : (decide (terrain s = some pc ∨ Mobile s pc ∨ Reserved c s pc) &&
          decide (pc.color = c → pc.kind ≠ .pawn → deep c s)) = true := by simpa [fits,hs] using (localTest s).2
        exact of_decide_eq_true (Bool.and_eq_true_iff.mp h).1
      · intro s pc hs
        have h : (decide (terrain s = some pc ∨ Mobile s pc ∨ Reserved c s pc) &&
          decide (pc.color = c → pc.kind ≠ .pawn → deep c s)) = true := by simpa [fits,hs] using (localTest s).2
        exact of_decide_eq_true (Bool.and_eq_true_iff.mp h).2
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
      | some pc =>
        apply Bool.and_eq_true_iff.mpr
        exact ⟨decide_eq_true (closed.2.1 _ _ hs), decide_eq_true (closed.2.2 _ _ hs)⟩

def certify (c : Color) (p : Position) : Bool :=
  check c p.board && decide (p.enPassant = none) &&
  !(p.castleShort .white || p.castleShort .black || p.castleLong .white || p.castleLong .black) &&
  decide ((p.board (rest c) = some ⟨c,.bishop⟩ ∧ p.board (swing c) = none) ∨
    (p.board (swing c) = some ⟨c,.bishop⟩ ∧ p.board (rest c) = none))

theorem certify_sound {c : Color} {g : Game} (yes : certify c g.pos = true) : Region c g := by
  simp only [certify,Bool.and_eq_true,Bool.not_eq_true',Bool.or_eq_false_iff,
    decide_eq_true_eq] at yes
  refine ⟨(check_spec _ _).mp yes.1.1.1,yes.1.1.2,?_,yes.2⟩
  intro d
  cases d
  · exact ⟨yes.1.2.1.1.1,yes.1.2.1.2⟩
  · exact ⟨yes.1.2.1.1.2,yes.1.2.2⟩

/-- The earlier region embeds without changing any position or history. -/
theorem old_region {c : Color} {g : Game} (old : ChessControlledWall.Region c g) : Region c g := by
  refine ⟨⟨old.1.1,?_,old.1.2.2⟩,old.2.1,old.2.2.1,old.2.2.2⟩
  intro s pc hs
  rcases old.1.2.1 s pc hs with pawn | mobile
  · exact Or.inl pawn
  · exact Or.inr (Or.inl mobile)

#print axioms old_region
#print axioms check_spec
#print axioms certify_sound
end ChessReservedWallCheck
