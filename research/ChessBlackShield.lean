import ChessHistorySearch
namespace ChessBlackShield
open OMA.S_wp_first_move_advantage_in_chess ChessMoveDecisions

set_option maxRecDepth 8192
set_option maxHeartbeats 3200000
def home : Square := (4,7)
def wall : List Square := [(3,6),(4,6),(5,6),(3,7),(5,7)]
def jumps : List Square := [(2,6),(3,5),(5,5),(6,6)]
def Shield (b : Board) : Prop :=
  (∀ s, b s = some ⟨.black,.king⟩ → s = home) ∧
  (∀ s ∈ wall, (b s).map Piece.color = some .black) ∧
  (∀ s ∈ jumps, b s ≠ some ⟨.white,.knight⟩)
def test (b : Board) : Bool :=
  ChessExecutable.squares.all (fun s => decide (s = home) || decide (b s ≠ some ⟨.black,.king⟩)) &&
    wall.all (fun s => decide ((b s).map Piece.color = some .black)) &&
    jumps.all (fun s => decide (b s ≠ some ⟨.white,.knight⟩))
private theorem squares_mem : ∀ s : Square, s ∈ ChessExecutable.squares := by decide
theorem test_sound {b : Board} (ok : test b = true) : Shield b := by
  obtain ⟨⟨ks,ws⟩,js⟩ := (show (_ ∧ _) ∧ _ by simpa only [test,Bool.and_eq_true] using ok)
  refine ⟨fun s hs => ?_, fun s h => of_decide_eq_true ((List.all_eq_true.mp ws) s h),
    fun s h => of_decide_eq_true ((List.all_eq_true.mp js) s h)⟩
  have v := List.all_eq_true.mp ks s (squares_mem s)
  by_contra ne
  have no : ¬ (b s ≠ some ⟨.black,.king⟩) := fun h => h hs
  simp [ne,no] at v

private theorem roc : ∀ s, RookLine s home → s ∈ wall ∨ ∃ t ∈ wall, Between s t home := by
  let dl (s t : Square) : Decidable (RookLine s t) := by unfold RookLine; infer_instance
  decide
private theorem bish : ∀ s, BishopLine s home → s ∈ wall ∨ ∃ t ∈ wall, Between s t home := by
  let dl (s t : Square) : Decidable (BishopLine s t) := by unfold BishopLine; infer_instance
  decide
private theorem horse : ∀ s, KnightJump s home → s ∈ jumps := by
  let dl (s t : Square) : Decidable (KnightJump s t) := by unfold KnightJump; infer_instance
  decide
private theorem king : ∀ s, KingStep s home → s ∈ wall := by
  let dl (s t : Square) : Decidable (KingStep s t) := by unfold KingStep; infer_instance
  decide
private theorem pawn : ∀ s, PawnDiagonal .white s home → s ∈ wall := by
  let dl (s t : Square) : Decidable (PawnDiagonal .white s t) := by unfold PawnDiagonal; infer_instance
  decide

theorem no_check {b : Board} (h : Shield b) : ¬ InCheck b .black := by
  rintro ⟨s,hk,a,⟨c,k⟩,ha,col,att⟩
  have eq := h.1 _ hk
  subst s
  change c = .white at col
  subst c
  have outside : a ∉ wall := by
    intro w
    have := h.2.1 _ w
    simp [ha] at this
  have slide (lines : a ∈ wall ∨ ∃ t ∈ wall, Between a t home) (clear : Clear b a home) : False := by
    obtain ⟨t,wt,between⟩ := lines.resolve_left outside
    have gt := h.2.1 t wt
    simp [clear _ between] at gt
  cases k with
  | king => exact outside (king _ att)
  | pawn => exact outside (pawn _ att)
  | knight => exact h.2.2 _ (horse _ att) ha
  | queen => exact att.1.elim (fun l => slide (roc _ l) att.2) (fun l => slide (bish _ l) att.2)
  | bishop => exact slide (bish _ att.1) att.2
  | rook => exact slide (roc _ att.1) att.2


private theorem update {b : Board} (h : Shield b) (t : Square) (v : Option Piece)
    (out : t ∉ wall) (kingFree : v ≠ some ⟨.black,.king⟩)
    (jumpFree : t ∈ jumps → v ≠ some ⟨.white,.knight⟩) :
    Shield (Function.update b t v) := by
  refine ⟨fun s hs => ?_, fun s ws => ?_, fun s js => ?_⟩
  · by_cases eq : s = t
    · subst s; exact False.elim (kingFree (by simpa using hs))
    · exact h.1 _ (by simpa [Function.update_of_ne eq] using hs)
  · have ne : s ≠ t := fun e => out (e ▸ ws)
    simpa [Function.update_of_ne ne] using h.2.1 s ws
  · by_cases eq : s = t
    · subst s; simpa using jumpFree js
    · simpa [Function.update_of_ne eq] using h.2.2 s js

private theorem not_ep {p : Position} {m : Move} (hm : Legal p m) (ep : p.enPassant = none) :
    ¬ (p.board m.src = some ⟨p.turn,.pawn⟩ ∧ m.src.1 ≠ m.dst.1 ∧ p.board m.dst = none) := by
  rintro ⟨pawn,diff,empty⟩
  obtain ⟨pc, hs, _, _, how⟩ := hm.1
  rw [pawn] at hs
  cases hs
  change PawnMove p m at how
  obtain ⟨step,_⟩ := how
  rcases step with a | b | ⟨_,cap | illegal⟩
  · exact diff (Fin.ext (by simpa [fileOf] using a.1.symm))
  · exact diff (Fin.ext (by simpa [fileOf] using b.1.symm))
  · obtain ⟨q,hq,_⟩ := cap
    rw [empty] at hq; contradiction
  · rw [ep] at illegal; contradiction

theorem after_quiet {p : Position} {m : Move} (white : p.turn = .white)
    (ep : p.enPassant = none) (h : Shield p.board) (hm : Legal p m)
    (out : m.dst ∉ wall) (jumpFree : m.dst ∉ jumps) : ¬ InCheck (play p m).board .black := by
  apply no_check
  obtain ⟨pc, hs, col, _, _⟩ := hm.1
  have source : m.src ∉ wall := by
    intro w
    have := h.2.1 _ w
    simp [hs,col,white] at this
  let moved := (p.board m.src).map fun piece => match m.promotion with
    | some k => (⟨piece.color,k⟩ : Piece)
    | none => piece
  let base : Board := Function.update (Function.update p.board m.src none) m.dst moved
  have safe : Shield base := by
    apply update (update h m.src none source (by simp) (by simp)) _ _ out _ (fun j => (jumpFree j).elim)
    cases pr : m.promotion <;> cases pc <;> simp_all [moved]
  have enPassantOff := not_ep hm ep
  rw [white] at enPassantOff
  change Shield (if _ then _ else if _ then _ else _)
  simp only [white, enPassantOff, if_false]
  split
  · exact update (update safe (7,0) none (by decide) (by simp) (by simp))
      (5,0) (some ⟨.white,.rook⟩) (by decide) (by decide) (by decide)
  · split
    · exact update (update safe (0,0) none (by decide) (by simp) (by simp))
        (3,0) (some ⟨.white,.rook⟩) (by decide) (by decide) (by decide)
    · exact safe

#print axioms after_quiet
end ChessBlackShield
