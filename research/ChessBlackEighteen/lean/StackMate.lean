import LowerSources

/-! A general obstruction to the fixed ...Nxb8 reply.  This is
    independent of the locations of every other White exterior man.
    It is a checkmate theorem for a family of boards, not a proof that
    White can force such a board from the initial position. -/
namespace ChessStackMate
open ChessB7Rules ChessB7Decisions
open ChessB7Retreat (upper exteriorWhite)
set_option maxHeartbeats 32000000
set_option maxRecDepth 10000

abbrev Case := Fin 4
abbrev a4 : Square := (0,3)
abbrev b5 : Square := (1,4)
abbrev c6 : Square := (2,5)
abbrev d7 : Square := (3,6)
abbrev b8 : Square := (1,7)
abbrev c8 : Square := (2,7)
abbrev d8 : Square := (3,7)
abbrev e8 : Square := (4,7)
def pin (r : Case) : Piece := ⟨.white,if r.val < 2 then .bishop else .queen⟩
def heavy (r : Case) : Piece := ⟨.white,if r.val % 2 = 0 then .rook else .queen⟩
def bk : Piece := ⟨.black,.king⟩
def layout (r : Case) : Board :=
  boardUpdate (boardUpdate (boardUpdate (ChessB7Retreat.shell 0) c6 none)
    b8 (some (heavy r))) a4 (some (pin r))

def Matches (b : Board) (r : Case) : Prop :=
  (∀ s, upper s → b s = layout r s) ∧ b a4 = some (pin r) ∧ exteriorWhite b

theorem upper_or_pin : ∀ (r : Case) (s : Square),
    ¬ upper s → s ≠ a4 → layout r s = none := by decide
theorem observed {b : Board} {r : Case} (h : Matches b r) (s : Square)
    {pc : Piece} (hs : layout r s = some pc) : b s = some pc := by
  by_cases hu : upper s
  · exact (h.1 s hu).trans hs
  · by_cases ha : s = a4
    · subst s
      simpa [layout,boardUpdate] using h.2.1.trans ((by rfl : layout r a4 = some (pin r)).symm.trans hs)
    · rw [upper_or_pin r s hu ha] at hs
      contradiction

theorem clear_project {b : Board} {r : Case} (h : Matches b r)
    {s t : Square} (hc : Clear b s t) : Clear (layout r) s t := by
  intro u hu
  cases e : layout r u with
  | none => rfl
  | some pc =>
    have hh := observed h u e
    rw [hc u hu] at hh
    contradiction

theorem reaches_project {b : Board} {r : Case} (h : Matches b r)
    {s t : Square} {pc : Piece} (hr : Reaches b pc s t) :
    Reaches (layout r) pc s t := by
  cases pc with
  | mk col k =>
    cases k <;> simp only [Reaches] at hr ⊢
    all_goals first | exact hr | exact ⟨hr.1,clear_project h hr.2⟩

theorem heavy_path : ∀ s : Square, Between b8 s e8 → s = c8 ∨ s = d8 := by decide
theorem short_path : ∀ s : Square, Between b8 s d8 → s = c8 := by decide
theorem pin_path : ∀ s : Square, Between a4 s e8 → s = b5 ∨ s = c6 ∨ s = d7 := by decide

theorem heavy_reach (b : Board) (r : Case) (k : Square)
    (line : RookLine b8 k) (clear : Clear b b8 k) :
    Reaches b (heavy r) b8 k := by
  by_cases h : r.val % 2 = 0
  · simp [heavy, h, Reaches, line, clear]
  · simp [heavy,h,Reaches,line,clear]

theorem pin_reach (b : Board) (r : Case) (clear : Clear b a4 e8) :
    Reaches b (pin r) a4 e8 := by
  have hline : BishopLine a4 e8 := by unfold BishopLine; decide
  by_cases h : r.val < 2
  · simp [pin,h,Reaches,hline,clear]
  · simp [pin,h,Reaches,hline,clear]

theorem check_e8 (b : Board) (r : Case)
    (hk : b e8 = some bk) (hh : b b8 = some (heavy r))
    (hc : b c8 = none) (hd : b d8 = none) : InCheck b .black := by
  refine ⟨e8,hk,b8,heavy r,hh,rfl,heavy_reach b r e8 (by decide) ?_⟩
  intro s hs
  rcases heavy_path s hs with rfl | rfl
  · exact hc
  · exact hd

theorem check_d8 (b : Board) (r : Case)
    (hk : b d8 = some bk) (hh : b b8 = some (heavy r))
    (hc : b c8 = none) : InCheck b .black := by
  refine ⟨d8,hk,b8,heavy r,hh,rfl,heavy_reach b r d8 (by decide) ?_⟩
  intro s hs
  rw [short_path s hs]
  exact hc

theorem check_pin (b : Board) (r : Case)
    (hk : b e8 = some bk) (hp : b a4 = some (pin r))
    (h5 : b b5 = none) (h6 : b c6 = none) (h7 : b d7 = none) : InCheck b .black := by
  refine ⟨e8,hk,a4,pin r,hp,rfl,pin_reach b r ?_⟩
  intro s hs
  rcases pin_path s hs with rfl | rfl | rfl
  · exact h5
  · exact h6
  · exact h7

theorem layout_keys : ∀ r : Case,
    layout r e8 = some bk ∧ layout r b8 = some (heavy r) ∧
    layout r c8 = none ∧ layout r d8 = none ∧
    layout r b5 = none ∧ layout r c6 = none := by decide

def pieceCanMove (r : Case) (s t : Square) : Prop :=
  match layout r s with
  | none => False
  | some pc => pc.color = .black ∧ pc.kind ≠ .king ∧ Reaches (layout r) pc s t
instance (r : Case) (s t : Square) : Decidable (pieceCanMove r s t) := by
  unfold pieceCanMove
  split <;> infer_instance
theorem only_queen_blocks : ∀ (r : Case) (s t : Square),
    (t = b8 ∨ t = c8 ∨ t = d8) → pieceCanMove r s t →
    s = d7 ∧ (t = c8 ∨ t = d8) := by decide

def destAllowed (r : Case) (s : Square) : Prop :=
  match layout r s with
  | none => True
  | some pc => pc.color ≠ .black
instance (r : Case) (s : Square) : Decidable (destAllowed r s) := by
  unfold destAllowed; split <;> infer_instance
theorem king_only_d8 : ∀ (r : Case) (t : Square),
    KingStep e8 t → destAllowed r t → t = d8 := by unfold KingStep; decide
def isBlackKind (r : Case) (s : Square) (k : Kind) : Prop :=
  layout r s = some ⟨.black,k⟩
theorem king_source : ∀ (r : Case) (s : Square), isBlackKind r s .king → s = e8 := by unfold isBlackKind; decide
theorem pawn_rank : ∀ (r : Case) (s : Square), isBlackKind r s .pawn → s.2.val < 7 := by unfold isBlackKind; decide

theorem noCastle {g : Position} {r : Case} (ht : g.turn = .black)
    (h : Matches g.board r) (m : Move) : ¬ (CastleShort g m ∨ CastleLong g m) := by
  have L := layout_keys r
  have hcheck := check_e8 g.board r
    ((h.1 e8 (by decide)).trans L.1)
    ((h.1 b8 (by decide)).trans L.2.1)
    ((h.1 c8 (by decide)).trans L.2.2.1)
    ((h.1 d8 (by decide)).trans L.2.2.2.1)
  have he : Attacked g.board .white e8 := by
    refine ⟨b8,heavy r,(h.1 b8 (by decide)).trans L.2.1,rfl,heavy_reach g.board r e8 (by decide) ?_⟩
    intro s hs
    rcases heavy_path s hs with rfl | rfl
    · exact (h.1 c8 (by decide)).trans L.2.2.1
    · exact (h.1 d8 (by decide)).trans L.2.2.2.1
  intro hc
  rcases hc with hc | hc
  · exact hc.2.2.2.2.2.2.2.1 (by simpa [ht,homeRank,Color.other,e8] using he)
  · exact hc.2.2.2.2.2.2.2.2.1 (by simpa [ht,homeRank,Color.other,e8] using he)

theorem pawn_lowers (g : Position) (m : Move) (ht : g.turn = .black)
    (hp : PawnMove g m) : m.dst.2.val < m.src.2.val := by
  rcases hp.1 with h | h | h
  · have h' := h.2.1
    simp [ht,forward,rankOf] at h'
    omega
  · have h' := h.2.2.1
    simp [ht,forward,rankOf] at h'
    omega
  · have h' := h.1.2
    simp [ht,forward,rankOf] at h'
    omega

theorem no_legal (g : Position) (r : Case) (ht : g.turn = .black)
    (h : Matches g.board r) (m : Move) : ¬ Legal g m := by
  intro hl
  obtain ⟨pc, hs, hcol, hdest, hmove⟩ := hl.1
  have hc : pc.color = .black := hcol.trans ht
  have hu : upper m.src := by
    by_cases x : upper m.src
    · exact x
    · have hbad := h.2.2 _ _ x hs
      rw [hc] at hbad
      contradiction
  have hp : layout r m.src = some pc := (h.1 _ hu).symm.trans hs
  have L := layout_keys r
  have K8 := (h.1 e8 (by decide)).trans L.1
  have H8 := (h.1 b8 (by decide)).trans L.2.1
  have C8 := (h.1 c8 (by decide)).trans L.2.2.1
  have D8 := (h.1 d8 (by decide)).trans L.2.2.2.1
  have B5 := (h.1 b5 (by decide)).trans L.2.2.2.2.1
  have C6 := (h.1 c6 (by decide)).trans L.2.2.2.2.2
  have dest_not_K : m.dst ≠ e8 := by
    intro he
    rw [he] at hdest
    exact hdest bk K8 ht.symm
  have finish : ¬ InCheck (play g m).board .black := by
    simpa [ht] using hl.2
  by_cases hpk : pc.kind = .pawn
  · have hpm : PawnMove g m := by simpa [hpk] using hmove
    have hh := pawn_lowers g m ht hpm
    have he : pc = ⟨.black,.pawn⟩ := by cases pc; simp_all
    have hs7 : m.src.2.val < 7 := pawn_rank r m.src (by simpa [isBlackKind,he] using hp)
    have hd7 : m.dst.2.val < 7 := Nat.lt_trans hh hs7
    have same8 (s : Square) (hr : s.2.val = 7) : (play g m).board s = g.board s := by
      have h1 : s ≠ m.src := by intro e; rw [e] at hr; omega
      have h2 : s ≠ m.dst := by intro e; rw [e] at hr; omega
      have h3 : s ≠ (m.dst.1,m.src.2) := by intro e; rw [e] at hr; simp at hr; omega
      simp [play,hs,he,ht,boardUpdate,h1,h2,h3]
      split <;> simp [boardUpdate,h1,h2,h3]
    exact finish (check_e8 _ r ((same8 e8 rfl).trans K8)
      ((same8 b8 rfl).trans H8) ((same8 c8 rfl).trans C8) ((same8 d8 rfl).trans D8))
  · have hv : m.promotion = none ∧
        (Reaches g.board pc m.src m.dst ∨
          (pc.kind = .king ∧ (CastleShort g m ∨ CastleLong g m))) := by simpa [hpk] using hmove
    have reach : Reaches g.board pc m.src m.dst := by
      rcases hv.2 with he | he
      · exact he
      · exact False.elim (noCastle ht h m he.2)
    by_cases hk : pc.kind = .king
    · have he : pc = bk := by cases pc; simp_all [bk]
      have hsrc := king_source r m.src (by simpa [isBlackKind,he,bk] using hp)
      have hd : destAllowed r m.dst := by
        unfold destAllowed
        split
        · trivial
        · rename_i q hq
          exact fun hb => hdest q (observed h _ hq) (hb.trans ht.symm)
      have hr : KingStep e8 m.dst := by simpa [he,bk,Reaches,hsrc] using reach
      have hdst := king_only_d8 r _ hr hd
      have after : (play g m).board =
          boardUpdate (boardUpdate g.board e8 none) d8 (some bk) := by
        simp [play,hv.1,ht,hsrc,hdst,K8,bk,homeRank]
      exact finish (check_d8 _ r (by simp [after,boardUpdate])
        (by simpa [after,boardUpdate] using H8) (by simpa [after,boardUpdate] using C8))
    · have after : (play g m).board =
          boardUpdate (boardUpdate g.board m.src none) m.dst (some pc) := by
        have hp' : pc ≠ ⟨.black,.pawn⟩ := fun e => hpk (congrArg Piece.kind e)
        have hk' : pc ≠ ⟨.black,.king⟩ := fun e => hk (congrArg Piece.kind e)
        simp [play, hs, ht, hv.1,hp',hk']
      have source_not (s : Square) (hbad : g.board s ≠ some pc) : s ≠ m.src := by
        intro e
        rw [e] at hbad
        exact hbad hs
      have nb : b8 ≠ m.src := source_not b8 (by rw [H8]; intro e; have hh := congrArg Piece.color (Option.some.inj e); simpa [heavy,hc] using hh)
      have nc : c8 ≠ m.src := source_not c8 (by simp [C8])
      have nd : d8 ≠ m.src := source_not d8 (by simp [D8])
      have ne : e8 ≠ m.src := source_not e8 (by rw [K8]; intro e; exact hk (congrArg Piece.kind (Option.some.inj e).symm))
      have Kpost : (play g m).board e8 = some bk := by simp [after,boardUpdate,ne,Ne.symm dest_not_K,K8]
      by_cases hb : m.dst = b8 ∨ m.dst = c8 ∨ m.dst = d8
      · have hm : pieceCanMove r m.src m.dst := by
          simp [pieceCanMove,hp,hc,hk,reaches_project h reach]
        obtain ⟨hsrc,hdst⟩ := only_queen_blocks r _ _ hb hm
        have ha : (play g m).board a4 = some (pin r) := by
          rcases hdst with hd | hd <;> simp [after,hsrc,hd,boardUpdate,h.2.1]
        have h5 : (play g m).board b5 = none := by
          rcases hdst with hd | hd <;> simp [after,hsrc,hd,boardUpdate,B5]
        have h6 : (play g m).board c6 = none := by
          rcases hdst with hd | hd <;> simp [after,hsrc,hd,boardUpdate,C6]
        have h7 : (play g m).board d7 = none := by
          rcases hdst with hd | hd <;> simp [after,hsrc,hd,boardUpdate]
        exact finish (check_pin _ r Kpost ha h5 h6 h7)
      · have hb' : b8 ≠ m.dst := fun e => hb (Or.inl e.symm)
        have hc' : c8 ≠ m.dst := fun e => hb (Or.inr (Or.inl e.symm))
        have hd' : d8 ≠ m.dst := fun e => hb (Or.inr (Or.inr e.symm))
        exact finish (check_e8 _ r Kpost
          (by simp [after,boardUpdate,nb,hb',H8])
          (by simp [after,boardUpdate,nc,hc',C8])
          (by simp [after,boardUpdate,nd,hd',D8]))

theorem stacked_mate (g : Position) (r : Case) (ht : g.turn = .black)
    (h : Matches g.board r) : Checkmate g := by
  have L := layout_keys r
  refine ⟨?_,?_⟩
  · rw [ht]
    exact check_e8 _ r ((h.1 e8 (by decide)).trans L.1)
      ((h.1 b8 (by decide)).trans L.2.1)
      ((h.1 c8 (by decide)).trans L.2.2.1)
      ((h.1 d8 (by decide)).trans L.2.2.2.1)
  · rintro ⟨m,hm⟩
    exact no_legal g r ht h m hm

#print axioms stacked_mate
end ChessStackMate
