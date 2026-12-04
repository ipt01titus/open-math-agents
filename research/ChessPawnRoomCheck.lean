import ChessPawnRooms
import ChessSparseWalls
namespace ChessPawnRoomCheck
open OMA.S_wp_first_move_advantage_in_chess ChessSealedPawns ChessPawnRooms
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
private instance (F : Shape) (d : Color) (s : Square) (pc : Piece) : Decidable (Fits F d s pc) := by
  unfold Fits; infer_instance
private instance (c : Color) (b : Board) : Decidable (Twinkle c b) := by unfold Twinkle; infer_instance

def fits (F : Shape) (d : Color) (b : Board) (s : Square) : Bool :=
  (match F.pawn s with | none => true | some pc => decide (b s = some pc)) &&
  (match b s with | none => true | some pc => decide (F.pawn s = some pc ∨ Fits F d s pc))
def check (F : Shape) (d : Color) (b : Board) := ChessExecutable.squares.all (fits F d b)

theorem check_spec (F : Shape) (d : Color) (b : Board) : check F d b = true ↔ Closed F d b := by
  have covers : ∀ s : Square, s ∈ ChessExecutable.squares := by decide
  constructor
  · intro test
    have localTest (s : Square) := Bool.and_eq_true_iff.mp (List.all_eq_true.mp test s (covers s))
    constructor
    · intro s pc hs; simpa [fits,hs] using (localTest s).1
    · intro s pc hs; exact of_decide_eq_true (by simpa [fits,hs] using (localTest s).2)
  · intro closed
    apply List.all_eq_true.mpr
    intro s _
    apply Bool.and_eq_true_iff.mpr
    constructor
    · cases hs : F.pawn s with
      | none => rfl
      | some pc => simpa [fits,hs] using closed.1 s pc hs
    · cases hs : b s with
      | none => rfl
      | some pc => exact decide_eq_true (closed.2 s pc hs)

def certify (F : Shape) (c : Color) (p : Position) :=
  check F c p.board && decide (p.enPassant = none) &&
  !(p.castleShort .white || p.castleShort .black || p.castleLong .white || p.castleLong .black) &&
  decide (Twinkle c p.board)

theorem certify_sound {F : Shape} {c : Color} {g : Game} (inside : PairInside F c)
    (yes : certify F c g.pos = true) : Region F c g := by
  simp only [certify,Bool.and_eq_true,Bool.not_eq_true',Bool.or_eq_false_iff,decide_eq_true_eq] at yes
  refine ⟨(check_spec _ _ _).mp yes.1.1.1,yes.1.1.2,?_,inside,yes.2⟩
  intro d
  cases d
  · exact ⟨yes.1.2.1.1.1,yes.1.2.1.2⟩
  · exact ⟨yes.1.2.1.1.2,yes.1.2.2⟩

private instance (F : Shape) (c : Color) : Decidable (PairInside F c) := by unfold PairInside; infer_instance

theorem sparse_inside (pat : ChessSparseWalls.Pattern) (l : ChessSparseWalls.Level) (c : Color) :
    PairInside (ChessSparseWalls.shape pat l) c := by
  have all : ∀ p : ChessSparseWalls.Pattern, ∀ k : ChessSparseWalls.Level,
      PairInside (ChessSparseWalls.shape p k) .white ∧ PairInside (ChessSparseWalls.shape p k) .black := by decide
  cases c
  · exact (all pat l).1
  · exact (all pat l).2

def sparse (c : Color) (p : Position) :=
  (List.finRange 3).any (fun l => (List.finRange 9).any (fun pat => certify (ChessSparseWalls.shape pat l) c p))

theorem sparse_nonloss {c : Color} {g : Game} (yes : sparse c g.pos = true) :
    Guarantees c (ChessBoundedSearch.nonloss c) g := by
  obtain ⟨l,_,step⟩ := List.any_eq_true.mp yes
  obtain ⟨pat,_,hit⟩ := List.any_eq_true.mp step
  exact ChessPawnRooms.nonloss (certify_sound (sparse_inside pat l c) hit)

#print axioms check_spec
#print axioms certify_sound
#print axioms sparse_nonloss
end ChessPawnRoomCheck
