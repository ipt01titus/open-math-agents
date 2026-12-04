import ChessBishopRetro

/-! A closed pawn barrier. White pawns occupy a4,b5,c4,d5,e4,f5,g4,h5.
The black pawns are one rank ahead on the same files. No pawn can move, and
the kings are confined to ranks 1–3 for White and ranks 7–8 for Black. -/
namespace ChessPawnWall
open OMA.S_wp_first_move_advantage_in_chess

def home (c : Color) (s : Square) : Prop :=
  match c with | .white => s.2.val ≤ 2 | .black => 6 ≤ s.2.val
private instance (c : Color) (s : Square) : Decidable (home c s) := by cases c <;> unfold home <;> infer_instance
private instance (a b : Square) : Decidable (KingStep a b) := by unfold KingStep; infer_instance
private instance (c : Color) (s t : Square) : Decidable (PawnDiagonal c s t) := by unfold PawnDiagonal; infer_instance

def terrain (s : Square) : Option Piece :=
  let r := 3 + s.1.val % 2
  if s.2.val = r then some ⟨.white,.pawn⟩ else if s.2.val = r+1 then some ⟨.black,.pawn⟩ else none

def board (w b : Square) (s : Square) : Option Piece :=
  if home .white s then (if s = w then some ⟨.white,.king⟩ else none)
  else if home .black s then (if s = b then some ⟨.black,.king⟩ else none)
  else terrain s

def Sealed (p : Position) : Prop := ∃ w b, home .white w ∧ home .black b ∧
  p.board = board w b ∧ p.enPassant = none

set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

private theorem terrain_pawn : ∀ s : Square, ∀ pc, terrain s = some pc → pc.kind = .pawn := by
  intro s pc h
  simp only [terrain] at h
  split at h
  · cases h; rfl
  · split at h <;> cases h; rfl

private theorem center (c : Color) : ∀ s : Square, terrain s = some ⟨c,.pawn⟩ →
    ¬ home .white s ∧ ¬ home .black s := by cases c <;> decide

private theorem standing {w b s : Square} {pc : Piece} (h : board w b s = some pc) :
    (s = w ∧ home .white s ∧ pc = ⟨.white,.king⟩) ∨
    (s = b ∧ home .black s ∧ pc = ⟨.black,.king⟩) ∨ terrain s = some pc := by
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

private theorem terrain_present {w b s : Square} {c : Color} (h : terrain s = some ⟨c,.pawn⟩) :
    board w b s = some ⟨c,.pawn⟩ := by
  obtain ⟨a,d⟩ := center _ _ h
  simpa [board,a,d] using h

private theorem remote (c : Color) : ∀ s t : Square, home c t → home c.other s → ¬ KingStep s t := by
  cases c <;> decide
private theorem pawn_far (c : Color) : ∀ s t : Square, home c t →
    terrain s = some ⟨c.other,.pawn⟩ → ¬ PawnDiagonal c.other s t := by cases c <;> decide
private theorem king_home {w b s : Square} {c : Color} (h : board w b s = some ⟨c,.king⟩) : home c s := by
  rcases standing h with ⟨_,hs,eq⟩ | ⟨_,hs,eq⟩ | pa
  · cases eq; exact hs
  · cases eq; exact hs
  · cases terrain_pawn _ _ pa

theorem no_check {w b : Square} (c : Color) : ¬ InCheck (board w b) c := by
  rintro ⟨k,hk,a,pc,ha,col,hit⟩
  have H := king_home hk
  rcases standing ha with ⟨_,hs,rfl⟩ | ⟨_,hs,rfl⟩ | pa
  · exact remote c a k H (col ▸ hs) hit
  · exact remote c a k H (col ▸ hs) hit
  · have kind := terrain_pawn _ _ pa
    have eq : pc = ⟨c.other,.pawn⟩ := by cases pc; simp_all
    subst pc
    exact pawn_far _ _ _ H pa hit

private theorem forward_block (c : Color) : ∀ a t : Square, terrain a = some ⟨c,.pawn⟩ →
    fileOf t = fileOf a → rankOf t = rankOf a + forward c → terrain t = some ⟨c.other,.pawn⟩ := by
  cases c <;> decide
private theorem off_start (c : Color) : ∀ a : Square, terrain a = some ⟨c,.pawn⟩ → a.2 ≠ pawnRank c := by
  cases c <;> decide
private theorem no_pawn_capture (c : Color) : ∀ a t : Square, terrain a = some ⟨c,.pawn⟩ →
    PawnDiagonal c a t → ¬ home .white t ∧ ¬ home .black t ∧ terrain t ≠ some ⟨c.other,.pawn⟩ := by
  cases c <;> decide

private theorem frozen {p : Position} {m : Move} {w b : Square}
    (brd : p.board = board w b) (ep : p.enPassant = none)
    (pa : terrain m.src = some ⟨p.turn,.pawn⟩) : ¬ PawnMove p m := by
  rintro ⟨advance,_⟩
  rcases advance with ⟨file,rank,empty⟩ | ⟨_,start,_⟩ | ⟨diag,cap | ep'⟩
  · rw [brd,terrain_present (forward_block _ _ _ pa file rank)] at empty
    contradiction
  · exact off_start _ _ pa start
  · obtain ⟨q,hq,col⟩ := cap
    obtain ⟨a,d,no⟩ := no_pawn_capture _ _ _ pa diag
    rw [brd] at hq
    have tq : terrain m.dst = some q := by simpa [board,a,d] using hq
    have eq : q = ⟨p.turn.other,.pawn⟩ := by
      have kind := terrain_pawn _ _ tq
      cases q; simp_all
    exact no (eq ▸ tq)
  · rw [ep] at ep'
    contradiction

private def partner (i : Fin 8) : Fin 8 := if i.val % 2 = 0 then i+1 else i-1
private def shield (t : Square) : Square := (partner t.1,4)
private theorem barrier (c : Color) : ∀ a t : Square, home c a → KingStep a t → ¬ home c t →
    terrain t = some ⟨c,.pawn⟩ ∨ (terrain (shield t) = some ⟨c.other,.pawn⟩ ∧
      PawnDiagonal c.other (shield t) t ∧ shield t ≠ t) := by cases c <;> decide

private theorem no_rook {w b s : Square} {c : Color} : board w b s ≠ some ⟨c,.rook⟩ := by
  intro h
  rcases standing h with ⟨_,_,bad⟩ | ⟨_,_,bad⟩ | pa
  · cases bad
  · cases bad
  · cases terrain_pawn _ _ pa

private theorem king_only {p : Position} {m : Move} (closed : Sealed p) (hm : Legal p m) :
    p.board m.src = some ⟨p.turn,.king⟩ ∧ m.promotion = none ∧ KingStep m.src m.dst := by
  obtain ⟨w,b,_,_,brd,ep⟩ := closed
  obtain ⟨pc, hs,col,_,how⟩ := hm.1
  have atSrc := hs
  rw [brd] at atSrc
  have k : pc.kind = .king := by
    rcases standing atSrc with ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩ | pa
    · rfl
    · rfl
    · have kind := terrain_pawn _ _ pa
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


private theorem stays {p : Position} {a t : Square} {w b : Square} (brd : p.board = board w b)
    (hk : p.board a = some ⟨p.turn,.king⟩) (step : KingStep a t) (hm : Legal p ⟨a,t,none⟩) :
    home p.turn t := by
  by_contra outside
  have ha := king_home (brd ▸ hk)
  rcases barrier p.turn a t ha step outside with blocked | ⟨pawn,att,diff⟩
  · obtain ⟨_,_,_,target,_⟩ := hm.1
    exact target ⟨p.turn,.pawn⟩ (brd ▸ terrain_present blocked) rfl
  · have sentry : p.board (shield t) = some ⟨p.turn.other,.pawn⟩ := brd ▸ terrain_present pawn
    have old : shield t ≠ a := by
      intro eq
      rw [eq,hk] at sentry
      have wrong := congrArg Piece.kind (Option.some.inj sentry)
      cases wrong
    apply hm.2
    rw [ChessBishopDraw.king_board hk step]
    exact ⟨t,by simp [ChessBishopDraw.upd],shield t,⟨p.turn.other,.pawn⟩,
      by simpa [ChessBishopDraw.upd,Function.update_of_ne diff,Function.update_of_ne old] using sentry,
      rfl,att⟩

private theorem disjoint {s : Square} (h : home .black s) : ¬ home .white s := by
  change 6 ≤ s.2.val at h; change ¬s.2.val ≤ 2; omega

private theorem moveW {w b t : Square} (hw : home .white w) (ht : home .white t) :
    ChessBishopDraw.upd (board w b) ⟨w,t,none⟩ ⟨.white,.king⟩ = board t b := by
  funext s
  by_cases dst : s = t
  · subst s; simp [ChessBishopDraw.upd,board,ht]
  · rw [ChessBishopDraw.upd, Function.update_of_ne dst]
    by_cases src : s = w
    · subst s; simp [board, hw, dst]
    · simp [board,src,dst]

private theorem moveB {w b t : Square} (hb : home .black b) (ht : home .black t) :
    ChessBishopDraw.upd (board w b) ⟨b,t,none⟩ ⟨.black,.king⟩ = board w t := by
  funext s
  by_cases dst : s = t
  · subst s; simp [ChessBishopDraw.upd,board,disjoint ht,ht]
  · rw [ChessBishopDraw.upd, Function.update_of_ne dst]
    by_cases src : s = b
    · subst s; simp [board, disjoint hb, hb, dst]
    · simp [board,src,dst]

private theorem white_location {w b s : Square} (h : board w b s = some ⟨.white,.king⟩) : s = w := by
  rcases standing h with ⟨eq,_,_⟩ | ⟨_,_,bad⟩ | pa
  · exact eq
  · cases bad
  · cases terrain_pawn _ _ pa

private theorem black_location {w b s : Square} (h : board w b s = some ⟨.black,.king⟩) : s = b := by
  rcases standing h with ⟨_,_,bad⟩ | ⟨eq,_,_⟩ | pa
  · cases bad
  · exact eq
  · cases terrain_pawn _ _ pa

theorem sealed_next {p : Position} {m : Move} (closed : Sealed p) (hm : Legal p m) :
    Sealed (play p m) := by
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

theorem dead {p : Position} (closed : Sealed p) : Dead p := by
  rintro ⟨q,path,mate⟩
  have stay : Sealed q := by
    clear mate
    induction path with
    | refl => exact closed
    | tail _ step ih =>
      obtain ⟨m,hm,rfl⟩ := step
      exact sealed_next ih hm
  obtain ⟨w,b,_,_,brd,_⟩ := stay
  exact no_check _ (brd ▸ mate.1)

theorem exact_draw {g : Game} (closed : Sealed g.pos) (c : Color) : ChessBishopRetro.ForcesDraw c g :=
  ChessBishopRetro.dead_draw c (dead closed)

def examplePos : Position := ⟨board (4,0) (4,7),.white,fun _ => false,fun _ => false,none⟩
theorem eighteen_pieces : ChessCaptureHistory.material examplePos.board = 18 := by decide
theorem eighteen_piece_draw : Dead examplePos := dead ⟨(4,0),(4,7),by decide,by decide,rfl,rfl⟩

#print axioms sealed_next
#print axioms dead
#print axioms eighteen_pieces
#print axioms eighteen_piece_draw
end ChessPawnWall
