import Decisions

/-! A counterexample to pruning the last observed arrival by the
    geometry of its destination relative to the black king. -/
namespace ChessLastArrival
open ChessB7Rules ChessB7Decisions
set_option maxHeartbeats 32000000
set_option maxRecDepth 32768

def start : Position where
  board := fun s =>
    if s = (2,7) ∨ s = (4,7) then some ⟨.black,.rook⟩
    else if s = (3,7) then some ⟨.black,.king⟩
    else if s = (2,6) ∨ s = (4,6) then some ⟨.black,.pawn⟩
    else if s = (3,3) then some ⟨.white,.knight⟩
    else if s = (3,2) then some ⟨.white,.rook⟩
    else if s = (0,0) then some ⟨.white,.king⟩ else none
  turn := .white
  castleShort := fun _ => false
  castleLong := fun _ => false
  enPassant := none

def uncover : Move := ⟨(3,3),(5,4),none⟩

def after : Position where
  board := fun s =>
    if s = (2,7) ∨ s = (4,7) then some ⟨.black,.rook⟩
    else if s = (3,7) then some ⟨.black,.king⟩
    else if s = (2,6) ∨ s = (4,6) then some ⟨.black,.pawn⟩
    else if s = (5,4) then some ⟨.white,.knight⟩
    else if s = (3,2) then some ⟨.white,.rook⟩
    else if s = (0,0) then some ⟨.white,.king⟩ else none
  turn := .black
  castleShort := fun _ => false
  castleLong := fun _ => false
  enPassant := none

theorem after_board : ∀ s, (play start uncover).board s = after.board s := by decide

theorem after_eq : play start uncover = after := by
  have h := funext after_board
  have hs : (play start uncover).castleShort = after.castleShort := by funext c; cases c <;> decide
  have hl : (play start uncover).castleLong = after.castleLong := by funext c; cases c <;> decide
  have ht : (play start uncover).turn = after.turn := rfl
  have he : (play start uncover).enPassant = after.enPassant := rfl
  cases e : play start uncover with
  | mk b t s l ep =>
    cases f : after with
    | mk b' t' s' l' ep' =>
      rw [e,f] at h hs hl ht he
      simp only [Position.mk.injEq]
      exact ⟨h,ht,hs,hl,he⟩

theorem not_initial_check : ¬ InCheck start.board .black := by decide

theorem move_legal : Legal start uncover := by decide

theorem landing_only : uncover.src.2.val < 4 ∧ 4 ≤ uncover.dst.2.val ∧
    start.board uncover.dst = none := by decide

theorem destination_not_attacking :
    ¬ RookLine uncover.dst (3,7) ∧ ¬ BishopLine uncover.dst (3,7) ∧
    ¬ KnightJump uncover.dst (3,7) ∧ ¬ KingStep uncover.dst (3,7) ∧
    ¬ PawnDiagonal .white uncover.dst (3,7) := by
  unfold uncover RookLine BishopLine KnightJump KingStep PawnDiagonal
  decide

theorem uncovered_rook : Reaches (play start uncover).board
    ⟨.white,.rook⟩ (3,2) (3,7) := by rw [after_eq]; decide

-- Only five black source squares need to be considered. This avoids
-- exponential kernel reduction of a single enormous existential decision.
def blackSource (s : Square) : Prop := match after.board s with
  | none => False
  | some pc => pc.color = .black
instance (s : Square) : Decidable (blackSource s) := by unfold blackSource; split <;> infer_instance
theorem sources : ∀ s : Square, blackSource s →
    s = (2,7) ∨ s = (4,7) ∨ s = (3,7) ∨ s = (2,6) ∨ s = (4,6) := by decide

theorem no_c8 : ¬ ∃ (t : Square) (k : Option Kind), Legal after ⟨(2,7),t,k⟩ := by decide
theorem no_e8 : ¬ ∃ (t : Square) (k : Option Kind), Legal after ⟨(4,7),t,k⟩ := by decide
theorem no_d8 : ¬ ∃ (t : Square) (k : Option Kind), Legal after ⟨(3,7),t,k⟩ := by decide
theorem no_c7 : ¬ ∃ (t : Square) (k : Option Kind), Legal after ⟨(2,6),t,k⟩ := by decide
theorem no_e7 : ¬ ∃ (t : Square) (k : Option Kind), Legal after ⟨(4,6),t,k⟩ := by decide

theorem last_landing_mates : Checkmate (play start uncover) := by
  rw [after_eq]
  refine ⟨⟨(3,7),by decide,(3,2),⟨.white,.rook⟩,by decide,rfl,by rw [← after_eq]; exact uncovered_rook⟩,?_⟩
  rintro ⟨⟨s,t,k⟩,legal⟩
  obtain ⟨pc,hs,hcol,_⟩ := legal.1
  have blk : blackSource s := by unfold blackSource; rw [hs]; exact hcol
  rcases sources s blk with rfl|rfl|rfl|rfl|rfl
  · exact no_c8 ⟨t,k,legal⟩
  · exact no_e8 ⟨t,k,legal⟩
  · exact no_d8 ⟨t,k,legal⟩
  · exact no_c7 ⟨t,k,legal⟩
  · exact no_e7 ⟨t,k,legal⟩

#print axioms not_initial_check
#print axioms move_legal
#print axioms landing_only
#print axioms destination_not_attacking
#print axioms uncovered_rook
#print axioms last_landing_mates
end ChessLastArrival
