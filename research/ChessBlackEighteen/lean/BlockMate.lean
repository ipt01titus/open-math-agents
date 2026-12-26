import StackMate
import B7King

/-! A second universal obstruction: after ...Qc8, Bxc6/Qxc6,
    ...Nd7 and Rxc8, Black is mated.  This is a local theorem about
    the resulting shell, not a forced line from the initial position. -/
namespace ChessBlockMate
open ChessB7Rules ChessB7Decisions
open ChessB7Retreat (upper exteriorWhite e8)
open ChessB7Sixteen (upperMatches emptyLower reaches_project)
open ChessStackMate (pawn_lowers)
set_option maxHeartbeats 32000000
set_option maxRecDepth 10000

abbrev b8 : Square := (1,7)
abbrev c8 : Square := (2,7)
abbrev d8 : Square := (3,7)
abbrev d7 : Square := (3,6)
abbrev f6 : Square := (5,5)
abbrev c6 : Square := (2,5)
def bk : Piece := ⟨.black,.king⟩
def wr : Piece := ⟨.white,.rook⟩
def layout (q : Bool) : Board :=
  boardUpdate (boardUpdate (boardUpdate (boardUpdate (boardUpdate
    (ChessB7Retreat.shell 0) b8 none) c8 (some wr))
    f6 none) d7 (some ⟨.black,.knight⟩))
    c6 (some ⟨.white,if q then .queen else .bishop⟩)

theorem low (q : Bool) : emptyLower (layout q) :=
  (by decide : ∀ (q : Bool) (s : Square), ¬ upper s → layout q s = none) q
theorem keys : ∀ q : Bool, layout q e8 = some bk ∧ layout q c8 = some wr ∧
    layout q d8 = none := by decide
theorem path : ∀ s : Square, Between c8 s e8 → s = d8 := by decide
theorem short_path : ∀ s : Square, ¬ Between c8 s d8 := by decide
theorem check_e8 (b : Board) (hk : b e8 = some bk)
    (hr : b c8 = some wr) (hd : b d8 = none) : InCheck b .black := by
  refine ⟨e8,hk,c8,wr,hr,rfl,?_,?_⟩
  · exact (by decide : RookLine c8 e8)
  · intro s hs
    rw [path s hs]
    exact hd
theorem check_d8 (b : Board) (hk : b d8 = some bk) (hr : b c8 = some wr) :
    InCheck b .black := by
  refine ⟨d8,hk,c8,wr,hr,rfl,?_,?_⟩
  · exact (by decide : RookLine c8 d8)
  · intro s hs
    exact False.elim (short_path s hs)

def canBlock (q : Bool) (s t : Square) : Prop :=
  match layout q s with
  | none => False
  | some pc => pc.color = .black ∧ pc.kind ≠ .king ∧ Reaches (layout q) pc s t
instance (q : Bool) (s t : Square) : Decidable (canBlock q s t) := by
  unfold canBlock
  split <;> infer_instance
theorem no_block : ∀ (q : Bool) (s t : Square), (t = c8 ∨ t = d8) → ¬ canBlock q s t := by decide
def allowed (q : Bool) (s : Square) : Prop :=
  match layout q s with
  | none => True
  | some pc => pc.color ≠ .black
instance (q : Bool) (s : Square) : Decidable (allowed q s) := by
  unfold allowed
  split <;> infer_instance
theorem only_d8 : ∀ (q : Bool) (s : Square), KingStep e8 s → allowed q s → s = d8 := by unfold KingStep; decide
theorem king_source : ∀ (q : Bool) (s : Square), layout q s = some bk → s = e8 := by decide
theorem pawn_rank : ∀ (q : Bool) (s : Square), layout q s = some ⟨.black,.pawn⟩ → s.2.val < 7 := by decide

theorem piece_known {b : Board} {q : Bool} (h : upperMatches b (layout q)) (s : Square) {pc : Piece}
    (hs : layout q s = some pc) : b s = some pc := by
  by_cases hu : upper s
  · exact (h s hu).trans hs
  · rw [low q s hu] at hs
    contradiction

theorem no_castle (g : Position) (m : Move) (ht : g.turn = .black)
    (he : Attacked g.board .white e8) : ¬ (CastleShort g m ∨ CastleLong g m) := by
  intro hc
  rcases hc with h | h
  · exact h.2.2.2.2.2.2.2.1 (by simpa [ht,homeRank,Color.other,e8] using he)
  · exact h.2.2.2.2.2.2.2.2.1 (by simpa [ht,homeRank,Color.other,e8] using he)

theorem no_legal (g : Position) (q : Bool) (ht : g.turn = .black)
    (h : upperMatches g.board (layout q)) (hw : exteriorWhite g.board) (m : Move) : ¬ Legal g m := by
  intro hl
  obtain ⟨pc, hs, hcol, hdest, hmove⟩ := hl.1
  have hc : pc.color = .black := hcol.trans ht
  have hu : upper m.src := by
    by_cases x : upper m.src
    · exact x
    · have hh := hw _ _ x hs
      rw [hc] at hh
      contradiction
  have hp := (h _ hu).symm.trans hs
  have L := keys q
  have K8 := piece_known h e8 L.1
  have R8 := piece_known h c8 L.2.1
  have D8 := (h d8 (by decide)).trans L.2.2
  have he : Attacked g.board .white e8 := by
    refine ⟨c8,wr,R8,rfl,?_,?_⟩
    · exact (by decide : RookLine c8 e8)
    · intro s hs
      rw [path s hs]
      exact D8
  have dest_not_K : m.dst ≠ e8 := by
    intro e
    rw [e] at hdest
    exact hdest bk K8 ht.symm
  have finish : ¬ InCheck (play g m).board .black := by simpa [ht] using hl.2
  by_cases hpk : pc.kind = .pawn
  · have pm : PawnMove g m := by simpa [hpk] using hmove
    have hh := pawn_lowers g m ht pm
    have eq : pc = ⟨.black,.pawn⟩ := by cases pc; simp_all
    have src7 : m.src.2.val < 7 := pawn_rank q m.src (by simpa [eq] using hp)
    have dst7 : m.dst.2.val < 7 := Nat.lt_trans hh src7
    have same8 (s : Square) (hr : s.2.val = 7) : (play g m).board s = g.board s := by
      have h1 : s ≠ m.src := by intro e; rw [e] at hr; omega
      have h2 : s ≠ m.dst := by intro e; rw [e] at hr; omega
      have h3 : s ≠ (m.dst.1,m.src.2) := by intro e; rw [e] at hr; simp at hr; omega
      simp [play,hs,eq,ht,boardUpdate,h1,h2,h3]
      split <;> simp [boardUpdate,h1,h2,h3]
    exact finish (check_e8 _ ((same8 e8 rfl).trans K8)
      ((same8 c8 rfl).trans R8) ((same8 d8 rfl).trans D8))
  · have hv : m.promotion = none ∧ (Reaches g.board pc m.src m.dst ∨
          (pc.kind = .king ∧ (CastleShort g m ∨ CastleLong g m))) := by simpa [hpk] using hmove
    have reach : Reaches g.board pc m.src m.dst := by
      rcases hv.2 with z | z
      · exact z
      · exact False.elim (no_castle g m ht he z.2)
    by_cases hk : pc.kind = .king
    · have eq : pc = bk := by cases pc; simp_all [bk]
      have hsrc := king_source q _ (by simpa [eq] using hp)
      have hd : allowed q m.dst := by
        unfold allowed
        split
        · trivial
        · rename_i p hp'
          exact fun hb => hdest p (piece_known h _ hp') (hb.trans ht.symm)
      have hr : KingStep e8 m.dst := by simpa [eq,bk,Reaches,hsrc] using reach
      have hdst := only_d8 q _ hr hd
      have after : (play g m).board =
          boardUpdate (boardUpdate g.board e8 none) d8 (some bk) := by
        simp [play,hv.1,ht,hsrc,hdst,K8,bk,homeRank]
      exact finish (check_d8 _ (by simp [after,boardUpdate])
        (by simpa [after,boardUpdate] using R8))
    · have after : (play g m).board =
          boardUpdate (boardUpdate g.board m.src none) m.dst (some pc) := by
        have hp' : pc ≠ ⟨.black,.pawn⟩ := fun e => hpk (congrArg Piece.kind e)
        have hk' : pc ≠ ⟨.black,.king⟩ := fun e => hk (congrArg Piece.kind e)
        simp [play,hs,ht,hv.1,hp',hk']
      have blocked : canBlock q m.src m.dst := by simp [canBlock,hp,hc,hk,reaches_project h (low q) reach]
      have nt : ¬ (m.dst = c8 ∨ m.dst = d8) := fun e => no_block q _ _ e blocked
      have nc : c8 ≠ m.src := by intro e; rw [e] at R8; rw [R8] at hs; have hh := congrArg Piece.color (Option.some.inj hs); simpa [wr,hc] using hh
      have nd : d8 ≠ m.src := by intro e; rw [e] at D8; rw [D8] at hs; contradiction
      have ne : e8 ≠ m.src := by intro e; rw [e] at K8; rw [K8] at hs; exact hk (congrArg Piece.kind (Option.some.inj hs).symm)
      have nc' : c8 ≠ m.dst := fun e => nt (Or.inl e.symm)
      have nd' : d8 ≠ m.dst := fun e => nt (Or.inr e.symm)
      exact finish (check_e8 _ (by simp [after,boardUpdate,ne,Ne.symm dest_not_K,K8])
        (by simp [after,boardUpdate,nc,nc',R8])
        (by simp [after,boardUpdate,nd,nd',D8]))

theorem knight_block_mate (g : Position) (q : Bool) (ht : g.turn = .black)
    (h : upperMatches g.board (layout q)) (hw : exteriorWhite g.board) : Checkmate g := by
  have L := keys q
  refine ⟨?_,?_⟩
  · rw [ht]
    exact check_e8 _ (piece_known h _ L.1) (piece_known h _ L.2.1) ((h d8 (by decide)).trans L.2.2)
  · rintro ⟨m,hm⟩
    exact no_legal g q ht h hw m hm

#print axioms knight_block_mate
end ChessBlockMate
