import ChessPawnWall
import ChessSparseWalls

namespace ChessCaptureBounds
open OMA.S_wp_first_move_advantage_in_chess ChessCaptureHistory
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

private theorem occ_le_one (v : Option Piece) : occupied v ≤ 1 := by cases v <;> simp [occupied]

private theorem short_clear {p : Position} {m : Move} (hm : Legal p m)
    (k : p.board m.src = some ⟨p.turn,.king⟩) (s : m.src = (4,homeRank p.turn))
    (t : m.dst = (6,homeRank p.turn)) : p.board (5,homeRank p.turn) = none := by
  obtain ⟨pc, hs, _, _, how⟩ := hm.1
  rw [k] at hs
  cases hs
  simp only [reduceCtorEq,if_false,Reaches,true_and] at how
  rcases how.2 with step | (castle | castle)
  · have := step.2.1
    norm_num [s,t,fileDist,fileOf] at this
  · exact castle.2.2.2.2.2.1
  · have := castle.2.1
    simp [t] at this

private theorem long_clear {p : Position} {m : Move} (hm : Legal p m)
    (k : p.board m.src = some ⟨p.turn,.king⟩) (s : m.src = (4,homeRank p.turn))
    (t : m.dst = (2,homeRank p.turn)) : p.board (3,homeRank p.turn) = none := by
  obtain ⟨pc, hs, _, _, how⟩ := hm.1
  rw [k] at hs
  cases hs
  simp only [reduceCtorEq,if_false,Reaches,true_and] at how
  rcases how.2 with step | (castle | castle)
  · have := step.2.1
    norm_num [s,t,fileDist,fileOf] at this
  · have := castle.2.1
    simp [t] at this
  · exact castle.2.2.2.2.2.2.2.1

private theorem shift_eq (b : Board) (s t : Square) (c : Color)
    (separate : t ≠ s) (rook : b s = some ⟨c,.rook⟩) (empty : b t = none) :
    material (Function.update (Function.update b s none) t (some ⟨c,.rook⟩)) = material b := by
  rw [material_update,material_update,Function.update_of_ne separate,rook,empty]
  simp [occupied]

/-- Castling moves the rook across an empty square, and an en-passant capture
has an empty destination. Therefore one legal move loses at most one unit. -/
theorem one_capture {p : Position} {m : Move} (hm : Legal p m) :
    material p.board - 1 ≤ material (play p m).board := by
  let moved := (p.board m.src).map (fun pc => match m.promotion with
    | some k => (⟨pc.color,k⟩ : Piece) | none => pc)
  let b₁ : Board := Function.update (Function.update p.board m.src none) m.dst moved
  let b₂ : Board := if p.board m.src = some ⟨p.turn,.pawn⟩ ∧ m.src.1 ≠ m.dst.1 ∧ p.board m.dst = none then
      Function.update b₁ (m.dst.1,m.src.2) none else b₁
  obtain ⟨pc,hs,turn,dst,_⟩ := hm.1
  have sep : m.dst ≠ m.src := fun eq => dst pc (eq.symm ▸ hs) turn
  have base : material b₁ = material p.board - occupied (p.board m.dst) := by
    dsimp only [b₁]
    rw [material_update,material_update,Function.update_of_ne sep,hs]
    simp [moved,hs,occupied]
  have low : material p.board - 1 ≤ material b₂ := by
    dsimp only [b₂]
    split
    · rename_i h
      rw [material_update,base,h.2.2]
      have := occ_le_one (b₁ (m.dst.1,m.src.2))
      simp only [occupied] at *
      omega
    · rw [base]
      have := occ_le_one (p.board m.dst)
      omega
  change _ ≤ material (ite _ (Function.update (Function.update b₂ _ none) _ _) (ite _ (Function.update (Function.update b₂ _ none) _ _) b₂))
  split
  · rename_i h
    obtain ⟨hk,src,tar⟩ := h
    have epOff : b₂ = b₁ := by simp [b₂,hk]
    rw [shift_eq _ _ _ _ (by simp) (by simpa [epOff,b₁,src,tar,Function.update_apply] using short_rook hm hk src tar)
      (by simpa [epOff,b₁,src,tar,Function.update_apply] using short_clear hm hk src tar)]
    exact low
  · split
    · rename_i h
      obtain ⟨hk,src,tar⟩ := h
      have epOff : b₂ = b₁ := by simp [b₂,hk]
      rw [shift_eq _ _ _ _ (by simp) (by simpa [epOff,b₁,src,tar,Function.update_apply] using long_rook hm hk src tar)
        (by simpa [epOff,b₁,src,tar,Function.update_apply] using long_clear hm hk src tar)]
      exact low
    · exact low

inductive Walk : Nat → Position → Position → Prop where
  | start (p : Position) : Walk 0 p p
  | move {n p q} (m : Move) : Walk n p q → Legal q m → Walk (n+1) p (play q m)

theorem minimum {p q : Position} {n : Nat} (walk : Walk n p q) :
    material p.board - n ≤ material q.board := by
  induction walk with
  | start => simp
  | move _ _ legal ih => have := one_capture legal; push_cast; omega

private theorem initial_units : material initial.pos.board = 32 := by decide

private theorem double_update (base : Board) (w b : Square) (distinct : w ≠ b)
    (emptyW : base w = none) (emptyB : base b = none) :
    material (Function.update (Function.update base w (some ⟨.white,.king⟩)) b (some ⟨.black,.king⟩)) =
      material base + 2 := by
  rw [material_update,material_update,Function.update_of_ne distinct.symm,emptyW,emptyB]
  simp [occupied]; omega

theorem sparse_count (pat : ChessSparseWalls.Pattern) (l : ChessSparseWalls.Level)
    {p : Position} (h : ChessSealedPawns.Sealed (ChessSparseWalls.shape pat l) p) :
    material p.board = if pat.val < 4 then 8 else 10 := by
  let F := ChessSparseWalls.shape pat l
  obtain ⟨w,b,hw,hb,board,_⟩ := h
  change F.room .white w = true at hw
  change F.room .black b = true at hb
  have dis : ∀ s, F.room .black s → ¬ F.room .white s := fun s => ChessSealedPawns.Correct.disjoint (F := F)
  have diff : w ≠ b := fun eq => dis b hb (eq ▸ hw)
  have vacant (s : Square) (room : F.room .white s ∨ F.room .black s) : F.pawn s = none := by
    cases hp : F.pawn s with
    | none => rfl
    | some pc =>
      have kind := ChessSealedPawns.Correct.terrain_pawn (F := F) _ _ hp
      cases pc with
      | mk c k =>
        change k = .pawn at kind
        subst k
        have center := ChessSealedPawns.Correct.center (F := F) _ _ hp
        exact False.elim (room.elim center.1 center.2)
  have eq : ChessSealedPawns.board F w b =
      Function.update (Function.update F.pawn w (some ⟨.white,.king⟩)) b (some ⟨.black,.king⟩) := by
    funext s
    by_cases atW : s = w
    · subst s; simp [ChessSealedPawns.board,hw,Function.update_of_ne diff]
    · by_cases atB : s = b
      · subst s; simp [ChessSealedPawns.board,hb,dis b hb]
      · rw [Function.update_of_ne atB,Function.update_of_ne atW]
        by_cases W : F.room .white s
        · simp [ChessSealedPawns.board,W,atW,vacant s (Or.inl W)]
        · by_cases B : F.room .black s
          · simp [ChessSealedPawns.board,W,B,atB,vacant s (Or.inr B)]
          · simp [ChessSealedPawns.board,W,B]
  have grid : ∀ pat l, material (ChessSparseWalls.shape pat l).pawn = (if pat.val < 4 then 6 else 8) := by decide
  rw [board]
  change material (ChessSealedPawns.board F w b) = _
  rw [eq,double_update _ _ _ diff (vacant w (Or.inl hw)) (vacant b (Or.inr hb))]
  change material (ChessSparseWalls.shape pat l).pawn + 2 = _
  rw [grid]
  split <;> rfl

theorem full_count {p : Position} (h : ChessPawnWall.Sealed p) : material p.board = 18 := by
  obtain ⟨w,b,hw,hb,eq,_⟩ := h
  have counts : ∀ u v : Square, u.2.val ≤ 2 → 6 ≤ v.2.val → material (ChessPawnWall.board u v) = 18 := by decide
  exact eq ▸ counts w b hw hb

theorem full_minimum {n : Nat} {q : Position} (route : Walk n initial.pos q) (wall : ChessPawnWall.Sealed q) :
    14 ≤ n := by
  have h := minimum route
  rw [initial_units,full_count wall] at h
  omega

theorem sparse_minimum {n : Nat} {q : Position} (pat : ChessSparseWalls.Pattern) (l : ChessSparseWalls.Level)
    (route : Walk n initial.pos q) (wall : ChessSealedPawns.Sealed (ChessSparseWalls.shape pat l) q) :
    (if pat.val < 4 then 24 else 22) ≤ n := by
  have h := minimum route
  rw [initial_units,sparse_count _ _ wall] at h
  split <;> split at h <;> omega

#print axioms one_capture
#print axioms full_minimum
#print axioms sparse_minimum
end ChessCaptureBounds
