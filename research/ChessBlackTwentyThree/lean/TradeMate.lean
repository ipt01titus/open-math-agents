import MateChecker

/-! The Qb5 mating mechanism after the Qxb8+ Kd7 Bxc6+ Kxc6
branch does not depend on the unknown lower-half White pieces.
The supporting rook b3 and the empty b4 are the only required
lower-half information. This proves the final mate universally,
not reachability of the preceding position or H2. -/
namespace ChessTradeMate
open ChessB7Rules ChessB7Decisions ChessStaticThreshold
set_option maxHeartbeats 0
set_option maxRecDepth 100000

abbrev b3 : Square := (1,2)
abbrev b4 : Square := (1,3)
abbrev b5 : Square := (1,4)
abbrev c6 : Square := (2,5)
def bk : Piece := ⟨.black,.king⟩
def wq : Piece := ⟨.white,.queen⟩
def wr : Piece := ⟨.white,.rook⟩
def bp : Piece := ⟨.black,.pawn⟩
def upper (s : Square) : Prop := 4 ≤ s.2.val
instance (s : Square) : Decidable (upper s) := by unfold upper; infer_instance
instance (s t : Square) : Decidable (KingStep s t) := by unfold KingStep; infer_instance
instance (s t : Square) : Decidable (BishopLine s t) := by unfold BishopLine; infer_instance
instance (s t : Square) : Decidable (RookLine s t) := by unfold RookLine; infer_instance
instance (s t : Square) (c : Color) : Decidable (PawnDiagonal c s t) := by unfold PawnDiagonal; infer_instance
def layout : Board := fun s =>
  if s = b3 then some wr else if s = b5 then some wq else
  if s = c6 then some bk else
  if s = (5,7) || s = (4,5) then some ⟨.black,.bishop⟩ else
  if s = (7,7) then some ⟨.black,.rook⟩ else
  if s = (5,5) then some ⟨.black,.knight⟩ else
  if s = (3,5) || (s.2 = 6 && s.1 ≠ 1 && s.1 ≠ 3) then some bp else none

def Matches (p : Position) : Prop :=
  (∀ s, upper s → p.board s = layout s) ∧
  (∀ s pc, ¬ upper s → p.board s = some pc → pc.color = .white) ∧
  p.board b3 = some wr ∧ p.board b4 = none

theorem lower_layout : ∀ s : Square, ¬ upper s → s ≠ b3 → layout s = none := by decide
theorem layout_king : ∀ s : Square, layout s = some bk → s = c6 := by decide
theorem layout_observed {p : Position} (h : Matches p) (s : Square) {pc : Piece}
    (hs : layout s = some pc) : p.board s = some pc := by
  by_cases hu : upper s
  · exact (h.1 s hu).trans hs
  · by_cases hr : s = b3
    · subst s; have eq : layout b3 = some wr := by decide
      rw [eq] at hs
      exact h.2.2.1.trans hs
    · rw [lower_layout s hu hr] at hs; contradiction

theorem clear_project {p : Position} (h : Matches p) {s t : Square}
    (cl : Clear p.board s t) : Clear layout s t := by
  intro u hu
  cases e : layout u with
  | none => rfl
  | some pc =>
    have hh := layout_observed h u e
    rw [cl u hu] at hh
    contradiction

theorem reaches_project {p : Position} (h : Matches p) {pc : Piece} {s t : Square}
    (hr : Reaches p.board pc s t) : Reaches layout pc s t := by
  cases pc with
  | mk co k =>
    cases k <;> simp only [Reaches] at hr ⊢
    all_goals first | exact hr | exact ⟨hr.1,clear_project h hr.2⟩

def canTakeQueen (s : Square) : Prop :=
  match layout s with
  | none => False
  | some pc => pc.color = .black ∧ pc.kind ≠ .king ∧
      (if pc.kind = .pawn then PawnDiagonal .black s b5 else Reaches layout pc s b5)
instance (s : Square) : Decidable (canTakeQueen s) := by
  unfold canTakeQueen
  split
  · infer_instance
  · rename_i pc _
    let _ : Decidable (if pc.kind = Kind.pawn then PawnDiagonal .black s b5 else Reaches layout pc s b5) := by split <;> infer_instance
    infer_instance
theorem no_take : ∀ s : Square, ¬ canTakeQueen s := by decide
theorem adjacent_clear : ∀ s : Square, ¬ Between b5 s c6 := by decide
theorem rook_path : ∀ s : Square, Between b3 s b5 → s = b4 := by decide

theorem original_check (b : Board) (hk : b c6 = some bk) (hq : b b5 = some wq) :
    InCheck b .black := by
  refine ⟨c6,hk,b5,wq,hq,rfl,?_,?_⟩
  · exact Or.inr (by decide : BishopLine b5 c6)
  · intro s hs; exact (adjacent_clear s hs).elim

-- In this position the black king is not on its castling square,
-- and the preceding queen move left no en-passant square.
theorem ordinary_board {p : Position} {m : Move} {pc : Piece}
    (ht : p.turn = .black) (ep : p.enPassant = none)
    (hs : p.board m.src = some pc) (col : pc.color = .black)
    (kingSrc : pc.kind = .king → m.src = c6) (legal : Legal p m) :
    (play p m).board =
      boardUpdate (boardUpdate p.board m.src none) m.dst
        (some (match m.promotion with | some k => ⟨pc.color,k⟩ | none => pc)) := by
  have moveRule := legal.1
  obtain ⟨r,hr,_,_,pm⟩ := moveRule
  have heq : r = pc := Option.some.inj (hr.symm.trans hs)
  subst r
  have noEP : ¬ (p.board m.src = some ⟨p.turn,.pawn⟩ ∧
      m.src.1 ≠ m.dst.1 ∧ p.board m.dst = none) := by
    intro ⟨hp,diag,empty⟩
    have pe : pc = ⟨p.turn,.pawn⟩ := Option.some.inj (hs.symm.trans hp)
    have pk : pc.kind = .pawn := by rw [pe]
    have pawn : PawnMove p m := by simpa [pk] using pm
    rcases pawn.1 with single | double | capt
    · exact diag (Fin.ext (by have z := single.1; simp [fileOf] at z; omega))
    · exact diag (Fin.ext (by have z := double.1; simp [fileOf] at z; omega))
    · rcases capt.2 with ⟨q,hq,_⟩ | h
      · rw [empty] at hq; contradiction
      · rw [ep] at h; contradiction
  have noKingHome : ¬ (p.board m.src = some ⟨p.turn,.king⟩ ∧ m.src = (4,homeRank p.turn)) := by
    intro ⟨h,src⟩
    have eq : pc = ⟨p.turn,.king⟩ := Option.some.inj (hs.symm.trans h)
    have x := kingSrc (by rw [eq])
    rw [x,ht] at src
    exact (by decide : c6 ≠ (4,homeRank .black)) src
  have noS : ¬ (p.board m.src = some ⟨p.turn,.king⟩ ∧
        m.src = (4,homeRank p.turn) ∧ m.dst = (6,homeRank p.turn)) :=
    fun h => noKingHome ⟨h.1,h.2.1⟩
  have noL : ¬ (p.board m.src = some ⟨p.turn,.king⟩ ∧
        m.src = (4,homeRank p.turn) ∧ m.dst = (2,homeRank p.turn)) :=
    fun h => noKingHome ⟨h.1,h.2.1⟩
  rw [hs] at noEP noS noL
  simp only [play,hs,Option.map_some,if_neg noEP,if_neg noS,if_neg noL]
  rfl

def destOK (s : Square) : Prop :=
  match layout s with | none => True | some pc => pc.color ≠ .black
instance (s : Square) : Decidable (destOK s) := by unfold destOK; split <;> infer_instance
theorem king_upper : ∀ t : Square, KingStep c6 t → upper t := by decide
theorem king_queen_line : ∀ t : Square, KingStep c6 t → destOK t → t ≠ b5 →
    Reaches (boardUpdate (boardUpdate layout c6 none) t (some bk)) wq b5 t := by decide
theorem king_path_upper : ∀ t s : Square, KingStep c6 t → destOK t →
    t ≠ b5 → Between b5 s t → upper s := by decide

theorem trade_mate (p : Position) (ht : p.turn = .black) (ep : p.enPassant = none)
    (h : Matches p) : Checkmate p := by
  have hk : p.board c6 = some bk := layout_observed h c6 (by decide)
  have hq : p.board b5 = some wq := layout_observed h b5 (by decide)
  refine ⟨by simpa [ht] using original_check p.board hk hq,?_⟩
  rintro ⟨m,legal⟩
  obtain ⟨pc,hs,hcol,hdest,pm⟩ := legal.1
  have col : pc.color = .black := hcol.trans ht
  have hu : upper m.src := by
    by_cases x : upper m.src
    · exact x
    · have bad := h.2.1 _ _ x hs
      rw [col] at bad; contradiction
  have hp : layout m.src = some pc := (h.1 _ hu).symm.trans hs
  have kingSrc : pc.kind = .king → m.src = c6 := by
    intro pk
    have eq : pc = bk := by cases pc; simp_all [bk]
    exact layout_king _ (by simpa [eq] using hp)
  have ordinary := ordinary_board ht ep hs col kingSrc legal
  have alive : ¬ InCheck (play p m).board .black := by simpa [ht] using legal.2
  by_cases pk : pc.kind = .king
  · have src := kingSrc pk
    have noPawn : pc.kind ≠ .pawn := by simp [pk]
    have geom : m.promotion = none ∧ (Reaches p.board pc m.src m.dst ∨
        (pc.kind = .king ∧ (CastleShort p m ∨ CastleLong p m))) := by simpa [noPawn] using pm
    have step : KingStep c6 m.dst := by
      rcases geom.2 with a | ⟨_,short|long⟩
      · simpa [Reaches,pk,src] using a
      · have e := short.1; rw [src,ht] at e; exact ((by decide : c6 ≠ (4,homeRank .black)) e).elim
      · have e := long.1; rw [src,ht] at e; exact ((by decide : c6 ≠ (4,homeRank .black)) e).elim
    have eq : pc = bk := by cases pc; simp_all [bk]
    have after : (play p m).board = boardUpdate (boardUpdate p.board c6 none) m.dst (some bk) := by
      simpa [src,geom.1,eq] using ordinary
    have kdst : (play p m).board m.dst = some bk := by simp [after,boardUpdate]
    have dOK : destOK m.dst := by
      unfold destOK
      rw [← h.1 _ (king_upper _ step)]
      split
      · trivial
      · rename_i r hr; exact fun ec => hdest _ hr (ec.trans ht.symm)
    by_cases cap : m.dst = b5
    · apply alive
      refine ⟨m.dst,kdst,b3,wr,?_,rfl,?_,?_⟩
      · simpa [after,boardUpdate,cap] using h.2.2.1
      · simpa [cap] using (by decide : RookLine b3 b5)
      · intro u uu
        rw [cap] at uu
        rw [rook_path u uu]
        simpa [after,boardUpdate,cap] using h.2.2.2
    · have hq' : (play p m).board b5 = some wq := by simp [after,boardUpdate,Ne.symm cap,hq]
      have r := king_queen_line _ step dOK cap
      apply alive
      refine ⟨m.dst,kdst,b5,wq,hq',rfl,r.1,?_⟩
      intro u uu
      have hh := r.2 u uu
      have same : (play p m).board u =
          (boardUpdate (boardUpdate layout c6 none) m.dst (some bk)) u := by
        rw [after]
        simp only [boardUpdate]
        rw [h.1 u (king_path_upper _ _ step dOK cap uu)]
      exact same.trans hh
  · have sc : m.src ≠ c6 := by
      intro e; rw [e,hk] at hs; have pe := Option.some.inj hs.symm
      exact pk (by rw [pe]; rfl)
    have dc : m.dst ≠ c6 := by intro e; rw [e] at hdest; exact hdest bk hk (by simp [bk,ht])
    have sq : m.src ≠ b5 := by
      intro e; rw [e,hq] at hs; have pe := Option.some.inj hs.symm
      rw [pe] at col; contradiction
    have dq : m.dst ≠ b5 := by
      intro e
      have can : canTakeQueen m.src := by
        unfold canTakeQueen; rw [hp]
        refine ⟨col,pk,?_⟩
        by_cases pawn : pc.kind = .pawn
        · rw [if_pos pawn]
          have pwn : PawnMove p m := by simpa [pawn] using pm
          rcases pwn.1 with single | double | hit
          · rw [e,hq] at single; simp at single
          · rw [e,hq] at double; simp at double
          · simpa [ht,e] using hit.1
        · rw [if_neg pawn]
          have reach : Reaches p.board pc m.src m.dst := by
            have hh : m.promotion = none ∧ (Reaches p.board pc m.src m.dst ∨
                (pc.kind = .king ∧ (CastleShort p m ∨ CastleLong p m))) := by simpa [pawn] using pm
            exact hh.2.resolve_right (fun k => pk k.1)
          exact reaches_project h (by simpa [e] using reach)
      exact no_take _ can
    apply alive
    apply original_check
    · simp [ordinary,boardUpdate,Ne.symm sc,Ne.symm dc,hk]
    · simp [ordinary,boardUpdate,Ne.symm sq,Ne.symm dq,hq]

#print axioms trade_mate
end ChessTradeMate
