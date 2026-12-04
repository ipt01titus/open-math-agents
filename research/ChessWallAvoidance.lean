import ChessPawnBarrierLimits

namespace ChessWallAvoidance
open OMA.S_wp_first_move_advantage_in_chess ChessCaptureHistory

set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

variable (side : Color)

/-- A pawn still on or behind its required last square. -/
def eligible (s : Square) : Prop :=
  match side with
  | .white => s.2.val < 4 ∨ (s.2.val = 4 ∧ s.1.val % 2 = 1)
  | .black => 4 < s.2.val ∨ (s.2.val = 4 ∧ s.1.val % 2 = 0)
private instance (s : Square) : Decidable (eligible side s) := by cases side <;> unfold eligible <;> infer_instance

def keep (s : Square) (v : Option Piece) : Option Piece :=
  if v = some ⟨side,.pawn⟩ ∧ eligible side s then some ⟨side,.pawn⟩ else none

def remaining (b : Board) := material (fun s => keep side s (b s))

private theorem update_count (b : Board) (s : Square) (v : Option Piece) :
    remaining side (Function.update b s v) = remaining side b + occupied (keep side s v) - occupied (keep side s (b s)) := by
  have eq : (fun t => keep side t (Function.update b s v t)) =
      Function.update (fun t => keep side t (b t)) s (keep side s v) := by
    funext t
    by_cases h : t = s
    · simp [h]
    · simp [Function.update_of_ne h]
  unfold remaining
  rw [eq,material_update]

private theorem clear (b : Board) (s : Square) : remaining side (Function.update b s none) ≤ remaining side b := by
  rw [update_count]
  have h := occ_nonnegative (keep side s (b s))
  simpa [keep,occupied] using h

private theorem castle (b : Board) (u v : Square) (c : Color) :
    remaining side (Function.update (Function.update b u none) v (some ⟨c,.rook⟩)) ≤ remaining side b := by
  have h := clear side b u
  rw [update_count]
  have z : occupied (keep side v (some ⟨c,.rook⟩)) = 0 := by simp [keep,occupied]
  have := occ_nonnegative (keep side v (Function.update b u none v))
  omega

theorem decreases {p : Position} {m : Move} (hm : Legal p m) :
    remaining side (play p m).board ≤ remaining side p.board := by
  obtain ⟨pc, hs, col, _, how⟩ := hm.1
  let moved := (p.board m.src).map (fun q => match m.promotion with
    | some k => (⟨q.color,k⟩ : Piece) | none => q)
  let b₁ : Board := Function.update (Function.update p.board m.src none) m.dst moved
  let b₂ : Board := if p.board m.src = some ⟨p.turn,.pawn⟩ ∧ m.src.1 ≠ m.dst.1 ∧ p.board m.dst = none then
      Function.update b₁ (m.dst.1,m.src.2) none else b₁
  have rate : occupied (keep side m.dst moved) ≤ occupied (keep side m.src (p.board m.src)) := by
    by_cases stays : moved = some ⟨side,.pawn⟩ ∧ eligible side m.dst
    · have color : pc.color = side := by
        cases pr : m.promotion with
        | none =>
          have eq : pc = ⟨side,.pawn⟩ := by simpa [moved,hs,pr] using stays.1
          exact congrArg Piece.color eq
        | some k =>
          have eq : (⟨pc.color,k⟩ : Piece) = ⟨side,.pawn⟩ := by simpa [moved,hs,pr] using stays.1
          exact congrArg Piece.color eq
      have kind : pc.kind = .pawn := by
        by_contra non
        rw [if_neg non] at how
        have eq : pc = ⟨side,.pawn⟩ := by simpa [moved,hs,how.1] using stays.1
        exact non (congrArg Piece.kind eq)
      have white : p.turn = side := col.symm.trans color
      rw [if_pos kind] at how
      have sg : eligible side m.src := by
        have dg := stays.2
        cases side <;> rcases how.1 with ⟨_,h,_⟩ | ⟨_,_,h,_⟩ | ⟨⟨_,h⟩,_⟩ <;>
          simp only [white,forward,rankOf,eligible] at h dg ⊢ <;> omega
      have eq : pc = ⟨side,.pawn⟩ := by cases pc; simp_all
      simp [keep,stays,hs,eq,sg]
    · simpa only [keep,if_neg stays,occupied] using (occ_nonnegative (keep side m.src (p.board m.src)))
  have base : remaining side b₁ ≤ remaining side p.board := by
    dsimp only [b₁]
    rw [update_count,update_count]
    have zero : occupied (keep side m.src none) = 0 := by simp [keep,occupied]
    have := occ_nonnegative (keep side m.dst (Function.update p.board m.src none m.dst))
    omega
  have ep : remaining side b₂ ≤ remaining side b₁ := by
    dsimp only [b₂]
    split
    · apply clear side
    · rfl
  change remaining side (ite _ (Function.update (Function.update b₂ _ none) _ _) (ite _ (Function.update (Function.update b₂ _ none) _ _) b₂)) ≤ _
  split
  · exact (castle side _ _ _ _).trans (ep.trans base)
  · split
    · exact (castle side _ _ _ _).trans (ep.trans base)
    · exact ep.trans base

theorem sealed_eight {p : Position} (h : ChessPawnWall.Sealed p) : remaining side p.board = 8 := by
  obtain ⟨w,b,_,_,brd,_⟩ := h
  have a : ∀ s, ChessPawnWall.home .white s → ChessPawnWall.terrain s = none := by unfold ChessPawnWall.home; decide
  have d : ∀ s, ChessPawnWall.home .black s → ChessPawnWall.terrain s = none := by unfold ChessPawnWall.home; decide
  have eq : ∀ s, keep side s (ChessPawnWall.board w b s) = keep side s (ChessPawnWall.terrain s) := by
    intro s
    by_cases hw : ChessPawnWall.home .white s
    · simp only [ChessPawnWall.board,if_pos hw,a s hw]
      split <;> simp [keep]
    · by_cases hb : ChessPawnWall.home .black s
      · simp only [ChessPawnWall.board,if_neg hw,if_pos hb,d s hb]
        split <;> simp [keep]
      · simp [ChessPawnWall.board,hw,hb]
  rw [brd,remaining,funext eq]
  cases side <;> decide

def Out (p : Position) := ∀ q, Relation.ReflTransGen Next p q → ¬ ChessPawnWall.Sealed q

theorem outside {p : Position} (h : remaining side p.board < 8) : Out p := by
  intro q path wall
  have hle : remaining side q.board ≤ remaining side p.board := by
    clear wall
    induction path with
    | refl => rfl
    | tail _ step ih =>
      obtain ⟨m,hm,rfl⟩ := step
      exact (decreases side hm).trans ih
  have := sealed_eight side wall
  omega

abbrev budget := remaining .white
theorem out {p : Position} (h : budget p.board < 8) : Out p := outside .white h

/-- Every opponent move is covered. The bound counts individual moves.
A branch ending at Out can never reach the wall again, at any later depth. -/
inductive ForcesExit (c : Color) : Nat → Position → Prop where
  | done {p n} : Out p → ForcesExit c n p
  | choose {p n} (m : Move) : p.turn = c → Legal p m → ForcesExit c n (play p m) → ForcesExit c (n+1) p
  | all {p n} : p.turn ≠ c → (∃ m, Legal p m) →
      (∀ m, Legal p m → ForcesExit c n (play p m)) → ForcesExit c (n+1) p

#print axioms decreases
#print axioms sealed_eight
#print axioms out
end ChessWallAvoidance
