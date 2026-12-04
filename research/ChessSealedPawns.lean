import ChessBishopRetro

/-! A geometric certificate for a frozen pawn board and two king regions.
Only local checks on single squares and pairs of squares are needed. -/
namespace ChessSealedPawns
open OMA.S_wp_first_move_advantage_in_chess

structure Shape where
  room : Color → Square → Bool
  pawn : Square → Option Piece
  shield : Color → Square → Square

class Correct (F : Shape) : Prop where
  terrain_pawn : ∀ s pc, F.pawn s = some pc → pc.kind = .pawn
  center : ∀ c s, F.pawn s = some ⟨c,.pawn⟩ → ¬ F.room .white s ∧ ¬ F.room .black s
  remote : ∀ c s t, F.room c t → F.room c.other s → ¬ KingStep s t
  pawn_far : ∀ c s t, F.room c t → F.pawn s = some ⟨c.other,.pawn⟩ → ¬ PawnDiagonal c.other s t
  forward_block : ∀ c a t, F.pawn a = some ⟨c,.pawn⟩ → fileOf t = fileOf a →
    rankOf t = rankOf a + forward c → F.pawn t = some ⟨c.other,.pawn⟩
  off_start : ∀ c a, F.pawn a = some ⟨c,.pawn⟩ → a.2 ≠ pawnRank c
  no_pawn_capture : ∀ c a t, F.pawn a = some ⟨c,.pawn⟩ → PawnDiagonal c a t →
    ¬ F.room .white t ∧ ¬ F.room .black t ∧ F.pawn t ≠ some ⟨c.other,.pawn⟩
  barrier : ∀ c a t, F.room c a → KingStep a t → ¬ F.room c t →
    F.pawn t = some ⟨c,.pawn⟩ ∨ (F.pawn (F.shield c t) = some ⟨c.other,.pawn⟩ ∧
      PawnDiagonal c.other (F.shield c t) t ∧ F.shield c t ≠ t)
  disjoint : ∀ {s}, F.room .black s → ¬ F.room .white s

def board (F : Shape) (w b : Square) (s : Square) : Option Piece :=
  if F.room .white s then (if s = w then some ⟨.white,.king⟩ else none)
  else if F.room .black s then (if s = b then some ⟨.black,.king⟩ else none)
  else F.pawn s

def Sealed (F : Shape) (p : Position) : Prop := ∃ w b, F.room .white w ∧ F.room .black b ∧
  p.board = board F w b ∧ p.enPassant = none


variable {F : Shape} [cert : Correct F]

omit cert in
private theorem standing {w b s : Square} {pc : Piece} (h : board F w b s = some pc) :
    (s = w ∧ F.room .white s ∧ pc = ⟨.white,.king⟩) ∨
    (s = b ∧ F.room .black s ∧ pc = ⟨.black,.king⟩) ∨ F.pawn s = some pc := by
  unfold board at h
  split at h
  · split at h
    · cases h; exact Or.inl ⟨by assumption,by assumption,rfl⟩
    · contradiction
  · split at h
    · split at h
      · cases h; exact Or.inr (Or.inl ⟨by assumption,by assumption,rfl⟩)
      · contradiction
    · exact Or.inr (Or.inr h)

private theorem terrain_present {w b s : Square} {c : Color} (h : F.pawn s = some ⟨c,.pawn⟩) :
    board F w b s = some ⟨c,.pawn⟩ := by
  obtain ⟨a,d⟩ := cert.center _ _ h
  simpa [board,a,d] using h

private theorem king_home {w b s : Square} {c : Color} (h : board F w b s = some ⟨c,.king⟩) : F.room c s := by
  rcases standing h with ⟨_,hs,eq⟩ | ⟨_,hs,eq⟩ | pa
  · cases eq; exact hs
  · cases eq; exact hs
  · cases cert.terrain_pawn _ _ pa

theorem no_check {w b : Square} (c : Color) : ¬ InCheck (board F w b) c := by
  rintro ⟨k,hk,a,pc,ha,col,hit⟩
  have H := king_home hk
  rcases standing ha with ⟨_,hs,rfl⟩ | ⟨_,hs,rfl⟩ | pa
  · exact cert.remote c a k H (col ▸ hs) hit
  · exact cert.remote c a k H (col ▸ hs) hit
  · have kind := cert.terrain_pawn _ _ pa
    have eq : pc = ⟨c.other,.pawn⟩ := by cases pc; simp_all
    subst pc
    exact cert.pawn_far _ _ _ H pa hit

private theorem frozen {p : Position} {m : Move} {w b : Square}
    (brd : p.board = board F w b) (ep : p.enPassant = none)
    (pa : F.pawn m.src = some ⟨p.turn,.pawn⟩) : ¬ PawnMove p m := by
  rintro ⟨advance,_⟩
  rcases advance with ⟨file,rank,empty⟩ | ⟨_,start,_⟩ | ⟨diag,cap | ep'⟩
  · rw [brd,terrain_present (cert.forward_block _ _ _ pa file rank)] at empty
    contradiction
  · exact cert.off_start _ _ pa start
  · obtain ⟨q,hq,col⟩ := cap
    obtain ⟨a,d,no⟩ := cert.no_pawn_capture _ _ _ pa diag
    rw [brd] at hq
    have tq : F.pawn m.dst = some q := by simpa [board,a,d] using hq
    have eq : q = ⟨p.turn.other,.pawn⟩ := by
      have kind := cert.terrain_pawn _ _ tq
      cases q; simp_all
    exact no (eq ▸ tq)
  · rw [ep] at ep'
    contradiction

private theorem no_rook {w b s : Square} {c : Color} : board F w b s ≠ some ⟨c,.rook⟩ := by
  intro h
  rcases standing h with ⟨_,_,bad⟩ | ⟨_,_,bad⟩ | pa
  · cases bad
  · cases bad
  · cases cert.terrain_pawn _ _ pa

private theorem king_only {p : Position} {m : Move} (closed : Sealed F p) (hm : Legal p m) :
    p.board m.src = some ⟨p.turn,.king⟩ ∧ m.promotion = none ∧ KingStep m.src m.dst := by
  obtain ⟨w,b,_,_,brd,ep⟩ := closed
  obtain ⟨pc, hs,col,_,how⟩ := hm.1
  have atSrc := hs
  rw [brd] at atSrc
  have k : pc.kind = .king := by
    rcases standing atSrc with ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩ | pa
    · rfl
    · rfl
    · have kind := cert.terrain_pawn _ _ pa
      rw [if_pos kind] at how
      have eq : pc = ⟨p.turn,.pawn⟩ := by cases pc; simp_all
      exact False.elim (frozen brd ep (eq ▸ pa) how)
  have eq : pc = ⟨p.turn,.king⟩ := by cases pc; simp_all
  subst pc
  simp only [reduceCtorEq,if_false] at how
  refine ⟨hs,how.1,?_⟩
  rcases how.2 with step | ⟨_,short | long⟩
  · exact step
  · exact False.elim (no_rook (brd ▸ short.2.2.2.2.1))
  · exact False.elim (no_rook (brd ▸ long.2.2.2.2.1))


private theorem stays {p : Position} {a t : Square} {w b : Square} (brd : p.board = board F w b)
    (hk : p.board a = some ⟨p.turn,.king⟩) (step : KingStep a t) (hm : Legal p ⟨a,t,none⟩) :
    F.room p.turn t := by
  by_contra outside
  have ha := king_home (brd ▸ hk)
  rcases cert.barrier p.turn a t ha step outside with blocked | ⟨pawn,att,diff⟩
  · obtain ⟨_,_,_,target,_⟩ := hm.1
    exact target ⟨p.turn,.pawn⟩ (brd ▸ terrain_present blocked) rfl
  · have sentry : p.board (F.shield p.turn t) = some ⟨p.turn.other,.pawn⟩ := brd ▸ terrain_present pawn
    have old : F.shield p.turn t ≠ a := by
      intro eq
      rw [eq,hk] at sentry
      have wrong := congrArg Piece.kind (Option.some.inj sentry)
      cases wrong
    apply hm.2
    rw [ChessBishopDraw.king_board hk step]
    exact ⟨t,by simp [ChessBishopDraw.upd],F.shield p.turn t,⟨p.turn.other,.pawn⟩,
      by simpa [ChessBishopDraw.upd,Function.update_of_ne diff,Function.update_of_ne old] using sentry,
      rfl,att⟩

omit cert in
private theorem moveW {w b t : Square} (hw : F.room .white w) (ht : F.room .white t) :
    ChessBishopDraw.upd (board F w b) ⟨w,t,none⟩ ⟨.white,.king⟩ = board F t b := by
  funext s
  by_cases dst : s = t
  · subst s; simp [ChessBishopDraw.upd,board,ht]
  · rw [ChessBishopDraw.upd, Function.update_of_ne dst]
    by_cases src : s = w
    · subst s; simp [board, hw, dst]
    · simp [board,src,dst]

private theorem moveB {w b t : Square} (hb : F.room .black b) (ht : F.room .black t) :
    ChessBishopDraw.upd (board F w b) ⟨b,t,none⟩ ⟨.black,.king⟩ = board F w t := by
  funext s
  by_cases dst : s = t
  · subst s; simp [ChessBishopDraw.upd,board,cert.disjoint ht,ht]
  · rw [ChessBishopDraw.upd, Function.update_of_ne dst]
    by_cases src : s = b
    · subst s; simp [board, cert.disjoint hb, hb, dst]
    · simp [board,src,dst]

private theorem white_location {w b s : Square} (h : board F w b s = some ⟨.white,.king⟩) : s = w := by
  rcases standing h with ⟨eq,_,_⟩ | ⟨_,_,bad⟩ | pa
  · exact eq
  · cases bad
  · cases cert.terrain_pawn _ _ pa

private theorem black_location {w b s : Square} (h : board F w b s = some ⟨.black,.king⟩) : s = b := by
  rcases standing h with ⟨_,_,bad⟩ | ⟨eq,_,_⟩ | pa
  · cases bad
  · exact eq
  · cases cert.terrain_pawn _ _ pa

theorem sealed_next {p : Position} {m : Move} (closed : Sealed F p) (hm : Legal p m) :
    Sealed F (play p m) := by
  obtain ⟨hk,pr,step⟩ := king_only closed hm
  obtain ⟨w,b,hw,hb,brd,_⟩ := closed
  rcases m with ⟨a,t,prom⟩
  change prom = none at pr
  subst prom
  have ht := stays brd hk step hm
  have king := ChessBishopDraw.king_board hk step
  have ep : (play p ⟨a,t,none⟩).enPassant = none := by simp [play,hk]
  cases turn : p.turn with
  | white =>
    rw [turn] at ht hk king
    have src : a = w := white_location (brd ▸ hk)
    subst a
    exact ⟨t,b,ht,hb,king.trans (brd ▸ moveW hw ht),ep⟩
  | black =>
    rw [turn] at ht hk king
    have src : a = b := black_location (brd ▸ hk)
    subst a
    exact ⟨w,t,hw,ht,king.trans (brd ▸ moveB hb ht),ep⟩

theorem dead {p : Position} (closed : Sealed F p) : Dead p := by
  rintro ⟨q,path,mate⟩
  have stay : Sealed F q := by
    clear mate
    induction path with
    | refl => exact closed
    | tail _ step ih =>
      obtain ⟨m,hm,rfl⟩ := step
      exact sealed_next ih hm
  obtain ⟨w,b,_,_,brd,_⟩ := stay
  exact no_check _ (brd ▸ mate.1)

theorem exact_draw {g : Game} (closed : Sealed F g.pos) (c : Color) : ChessBishopRetro.ForcesDraw c g :=
  ChessBishopRetro.dead_draw c (dead closed)


#print axioms sealed_next
#print axioms dead
end ChessSealedPawns
