import ChessPawnWall

namespace ChessPawnBarrierLimits
open OMA.S_wp_first_move_advantage_in_chess ChessCaptureHistory
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

/-- Count pawns only, retaining the original material measure. -/
def pawnPiece : Option Piece → Option Piece
  | none => none
  | some pc => if pc.kind = .pawn then some pc else none

def pawnCount (b : Board) := material (fun s => pawnPiece (b s))

private theorem update_count (b : Board) (s : Square) (v : Option Piece) :
    pawnCount (Function.update b s v) = pawnCount b + occupied (pawnPiece v) - occupied (pawnPiece (b s)) := by
  have eq : (fun t => pawnPiece (Function.update b s v t)) =
      Function.update (fun t => pawnPiece (b t)) s (pawnPiece v) := by
    funext t
    by_cases h : t = s
    · simp [h]
    · simp [Function.update_of_ne h]
  unfold pawnCount
  rw [eq,material_update]

private theorem clearing (b : Board) (s : Square) : pawnCount (Function.update b s none) ≤ pawnCount b := by
  rw [update_count]
  have := occ_nonnegative (pawnPiece (b s))
  simp only [pawnPiece,occupied] at *
  omega

private theorem castling (b : Board) (u v : Square) (c : Color) :
    pawnCount (Function.update (Function.update b u none) v (some ⟨c,.rook⟩)) ≤ pawnCount b := by
  have h := clearing b u
  rw [update_count]
  have := occ_nonnegative (pawnPiece (Function.update b u none v))
  simp only [pawnPiece,reduceCtorEq,if_false,occupied] at *
  omega

theorem nonincreasing {p : Position} {m : Move} (hm : Legal p m) :
    pawnCount (play p m).board ≤ pawnCount p.board := by
  obtain ⟨pc, hs, _, _, how⟩ := hm.1
  let moved := (p.board m.src).map (fun q => match m.promotion with
    | some k => (⟨q.color,k⟩ : Piece) | none => q)
  let b₁ : Board := Function.update (Function.update p.board m.src none) m.dst moved
  let b₂ : Board := if p.board m.src = some ⟨p.turn,.pawn⟩ ∧ m.src.1 ≠ m.dst.1 ∧ p.board m.dst = none then
      Function.update b₁ (m.dst.1,m.src.2) none else b₁
  have rate : occupied (pawnPiece moved) ≤ occupied (pawnPiece (p.board m.src)) := by
    by_cases pawn : pc.kind = .pawn
    · rw [hs]
      cases prom : m.promotion with
      | none => simp [moved,hs,prom]
      | some k => by_cases kind : k = .pawn <;> simp [moved,hs,prom,pawnPiece,pawn,kind,occupied]
    · rw [if_neg pawn] at how
      simp [moved, hs, how.1]
  have base : pawnCount b₁ ≤ pawnCount p.board := by
    dsimp only [b₁]
    rw [update_count,update_count]
    have := occ_nonnegative (pawnPiece (Function.update p.board m.src none m.dst))
    simp only [pawnPiece,occupied] at *
    omega
  have ep : pawnCount b₂ ≤ pawnCount b₁ := by
    dsimp only [b₂]
    split
    · apply clearing
    · rfl
  change pawnCount (ite _ (Function.update (Function.update b₂ _ none) _ _) (ite _ (Function.update (Function.update b₂ _ none) _ _) b₂)) ≤ _
  split
  · exact (castling _ _ _ _).trans (ep.trans base)
  · split
    · exact (castling _ _ _ _).trans (ep.trans base)
    · exact ep.trans base

theorem along {p q : Position} (path : Relation.ReflTransGen Next p q) : pawnCount q.board ≤ pawnCount p.board := by
  induction path with
  | refl => rfl
  | tail _ step ih =>
    obtain ⟨m,hm,rfl⟩ := step
    exact (nonincreasing hm).trans ih

theorem wall_sixteen {p : Position} (h : ChessPawnWall.Sealed p) : pawnCount p.board = 16 := by
  obtain ⟨w,b,_,_,brd,_⟩ := h
  have a : ∀ s, ChessPawnWall.home .white s → ChessPawnWall.terrain s = none := by
    unfold ChessPawnWall.home; decide
  have d : ∀ s, ChessPawnWall.home .black s → ChessPawnWall.terrain s = none := by
    unfold ChessPawnWall.home; decide
  have eq : ∀ s, pawnPiece (ChessPawnWall.board w b s) = pawnPiece (ChessPawnWall.terrain s) := by
    intro s
    by_cases hw : ChessPawnWall.home .white s
    · simp only [ChessPawnWall.board,if_pos hw,a s hw]
      split <;> rfl
    · by_cases hb : ChessPawnWall.home .black s
      · simp only [ChessPawnWall.board,if_neg hw,if_pos hb,d s hb]
        split <;> rfl
      · simp [ChessPawnWall.board,hw,hb]
  rw [brd,pawnCount,funext eq]
  decide

theorem excluded {p q : Position} (below : pawnCount p.board < 16) (path : Relation.ReflTransGen Next p q) :
    ¬ ChessPawnWall.Sealed q := by
  intro closed
  have := along path
  have := wall_sixteen closed
  omega

def e4 : Move := ⟨(4,1),(4,3),none⟩
def d5 : Move := ⟨(3,6),(3,4),none⟩
def exd5 : Move := ⟨(4,3),(3,4),none⟩
def p1 := play initial.pos e4
def p2 := play p1 d5
def p3 := play p2 exd5

theorem opening : Relation.ReflTransGen Next initial.pos p3 :=
  ((Relation.ReflTransGen.single (show Next initial.pos p1 from ⟨e4,by decide,rfl⟩)).tail
    (show Next p1 p2 from ⟨d5,by decide,rfl⟩)).tail ⟨exd5,by decide,rfl⟩

theorem after_exchange : pawnCount p3.board = 15 := by decide
theorem wall_unreachable (q : Position) (path : Relation.ReflTransGen Next p3 q) : ¬ ChessPawnWall.Sealed q :=
  excluded (by rw [after_exchange]; decide) path

#print axioms nonincreasing
#print axioms wall_sixteen
#print axioms opening
#print axioms wall_unreachable
end ChessPawnBarrierLimits
