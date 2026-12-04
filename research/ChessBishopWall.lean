import ChessPawnWall

/-! A pawn barrier that also retains bishops behind the wall. The board may
contain any number of kings and chain-coloured bishops in their respective
regions. The examples below use exactly one king per side. -/
namespace ChessBishopWall
open OMA.S_wp_first_move_advantage_in_chess ChessPawnWall ChessBishopDraw

set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

def chain : Color → Nat | .white => 1 | .black => 0
def Mobile (s : Square) (pc : Piece) : Prop :=
  home pc.color s ∧ (pc.kind = .king ∨ (pc.kind = .bishop ∧ shade s = chain pc.color))

def Closed (b : Board) : Prop :=
  (∀ s pc, terrain s = some pc → b s = some pc) ∧
  ∀ s pc, b s = some pc → terrain s = some pc ∨ Mobile s pc

private instance (a b : Square) : Decidable (KingStep a b) := by unfold KingStep; infer_instance
private instance (a b : Square) : Decidable (BishopLine a b) := by unfold BishopLine; infer_instance
private instance (c : Color) (a b : Square) : Decidable (PawnDiagonal c a b) := by unfold PawnDiagonal; infer_instance

private theorem terrain_kind : ∀ s : Square, ∀ pc, terrain s = some pc → pc.kind = .pawn := by
  intro s pc h
  simp only [terrain] at h
  split at h
  · cases h; rfl
  · split at h
    · cases h; rfl
    · cases h
private theorem terrain_middle (c : Color) : ∀ s : Square, terrain s = some ⟨c,.pawn⟩ →
    ¬ home .white s ∧ ¬ home .black s := by cases c <;> decide
private theorem empty_home (c : Color) : ∀ s : Square, home c s → terrain s = none := by cases c <;> decide
private theorem no_pawns_in_home {s : Square} {pc : Piece} (t : terrain s = some pc) (h : home pc.color s) : False := by
  rw [empty_home _ _ h] at t
  contradiction

private theorem pawn_forward (c : Color) : ∀ a t : Square, terrain a = some ⟨c,.pawn⟩ →
    fileOf t = fileOf a → rankOf t = rankOf a + forward c → terrain t = some ⟨c.other,.pawn⟩ := by cases c <;> decide
private theorem off_start (c : Color) : ∀ a : Square, terrain a = some ⟨c,.pawn⟩ → a.2 ≠ pawnRank c := by cases c <;> decide
private theorem pawn_diagonal (c : Color) : ∀ a t : Square, terrain a = some ⟨c,.pawn⟩ →
    PawnDiagonal c a t → ¬ home .white t ∧ ¬ home .black t ∧ terrain t ≠ some ⟨c.other,.pawn⟩ := by cases c <;> decide

private def partner (i : Fin 8) : Fin 8 := if i.val % 2 = 0 then i+1 else i-1
private def shield (t : Square) : Square := (partner t.1,4)
private theorem king_barrier (c : Color) : ∀ a t : Square, home c a → KingStep a t → ¬ home c t →
    terrain t = some ⟨c,.pawn⟩ ∨ (terrain (shield t) = some ⟨c.other,.pawn⟩ ∧
      PawnDiagonal c.other (shield t) t ∧ shield t ≠ t) := by cases c <;> decide
private theorem kings_remote (c : Color) : ∀ a t : Square, home c.other a → home c t → ¬ KingStep a t := by cases c <;> decide
private theorem pawns_remote (c : Color) : ∀ a t : Square, terrain a = some ⟨c.other,.pawn⟩ →
    home c t → ¬ PawnDiagonal c.other a t := by cases c <;> decide
private theorem shade_preserved : ∀ a t : Square, BishopLine a t → shade a = shade t := by decide

private theorem bishop_barrier (c : Color) : ∀ a t : Square, home c a →
    shade a = chain c → BishopLine a t → ¬ home c t →
    terrain t = some ⟨c,.pawn⟩ ∨ ∃ mid : Square, Between a mid t ∧ terrain mid = some ⟨c,.pawn⟩ := by
  cases c <;> decide

private theorem outside_bishop {b : Board} (closed : Closed b) {a t : Square} {c : Color}
    (loc : home c a) (colour : shade a = chain c) (diagonal : BishopLine a t) (clear : Clear b a t)
    (out : ¬ home c t) : b t = some ⟨c,.pawn⟩ := by
  rcases bishop_barrier _ _ _ loc colour diagonal out with dst | ⟨mid,between,blocked⟩
  · exact closed.1 _ _ dst
  · have := clear mid between
    rw [closed.1 _ _ blocked] at this
    contradiction

private theorem king_home {b : Board} (closed : Closed b) {k : Square} {c : Color}
    (h : b k = some ⟨c,.king⟩) : home c k := by
  rcases closed.2 _ _ h with pawn | mobile
  · cases terrain_kind _ _ pawn
  · exact mobile.1

theorem no_check {b : Board} (closed : Closed b) (c : Color) : ¬ InCheck b c := by
  rintro ⟨k,hk,a,pc,ha,col,hit⟩
  have K := king_home closed hk
  rcases closed.2 _ _ ha with pawn | mobile
  · have kind := terrain_kind _ _ pawn
    have eq : pc = ⟨c.other,.pawn⟩ := by cases pc; simp_all
    subst pc
    exact pawns_remote _ _ _ pawn K hit
  · rcases mobile.2 with king | ⟨bishop,tint⟩
    · simp only [Reaches,king] at hit
      exact kings_remote _ _ _ (col ▸ mobile.1) K hit
    · simp only [Reaches,bishop] at hit
      have far : ¬ home pc.color k := by
        cases c <;> simp only [Color.other] at col <;> simp_all [home] <;> omega
      have wrong := outside_bishop closed mobile.1 tint hit.1 hit.2 far
      rw [hk] at wrong
      cases congrArg Piece.kind (Option.some.inj wrong)

private theorem frozen {p : Position} {m : Move} (closed : Closed p.board) (ep : p.enPassant = none)
    (pa : terrain m.src = some ⟨p.turn,.pawn⟩) : ¬ PawnMove p m := by
  rintro ⟨how,_⟩
  rcases how with ⟨file,rank,empty⟩ | ⟨_,start,_⟩ | ⟨diag,cap | ep'⟩
  · rw [closed.1 _ _ (pawn_forward _ _ _ pa file rank)] at empty
    contradiction
  · exact off_start _ _ pa start
  · obtain ⟨q,hq,col⟩ := cap
    obtain ⟨a,d,no⟩ := pawn_diagonal _ _ _ pa diag
    rcases closed.2 _ _ hq with pawn | mobile
    · have eq : q = ⟨p.turn.other,.pawn⟩ := by
        have kind := terrain_kind _ _ pawn
        cases q; simp_all
      exact no (eq ▸ pawn)
    · have bad : ¬ home q.color m.dst := by cases q.color <;> assumption
      exact bad mobile.1
  · rw [ep] at ep'
    contradiction

private theorem no_rook {b : Board} (closed : Closed b) (c : Color) (s : Square) : b s ≠ some ⟨c,.rook⟩ := by
  intro eq
  rcases closed.2 _ _ eq with pawn | ⟨_,king | ⟨bishop,_⟩⟩
  · cases terrain_kind _ _ pawn
  · cases king
  · cases bishop

theorem moving {p : Position} {m : Move} (closed : Closed p.board) (ep : p.enPassant = none)
    (hm : Legal p m) :
    ∃ pc, p.board m.src = some pc ∧ pc.color = p.turn ∧ Mobile m.src pc ∧
      m.promotion = none ∧ Reaches p.board pc m.src m.dst ∧
      (play p m).board = upd p.board m pc := by
  obtain ⟨pc,hs,col,dst,how⟩ := hm.1
  have mobile : Mobile m.src pc := by
    rcases closed.2 _ _ hs with pawn | mobile
    · have kind := terrain_kind _ _ pawn
      have eq : pc = ⟨p.turn,.pawn⟩ := by cases pc; simp_all
      rw [if_pos kind] at how
      exact False.elim (frozen closed ep (eq ▸ pawn) how)
    · exact mobile
  have np : pc.kind ≠ .pawn := by rcases mobile.2 with h | ⟨h,_⟩ <;> simp [h]
  rw [if_neg np] at how
  have reach : Reaches p.board pc m.src m.dst := by
    rcases how.2 with yes | ⟨_,castle | castle⟩
    · exact yes
    · exact False.elim (no_rook closed _ _ castle.2.2.2.2.1)
    · exact False.elim (no_rook closed _ _ castle.2.2.2.2.1)
  have noShort : ¬(p.board m.src = some ⟨p.turn,.king⟩ ∧ m.src = (4,homeRank p.turn) ∧ m.dst = (6,homeRank p.turn)) :=
    fun ⟨king,start,finish⟩ => no_rook closed _ _ (ChessCaptureHistory.short_rook hm king start finish)
  have noLong : ¬(p.board m.src = some ⟨p.turn,.king⟩ ∧ m.src = (4,homeRank p.turn) ∧ m.dst = (2,homeRank p.turn)) :=
    fun ⟨king,start,finish⟩ => no_rook closed _ _ (ChessCaptureHistory.long_rook hm king start finish)
  have noPawn : p.board m.src ≠ some ⟨p.turn,.pawn⟩ := by
    rw [hs]; intro h; exact np (congrArg Piece.kind (Option.some.inj h))
  refine ⟨pc,hs,col,mobile,how.1,reach,?_⟩
  simp only [play,if_neg noShort,if_neg noLong,noPawn,false_and,if_false]
  simp [upd,hs,how.1]

theorem stays {p : Position} {m : Move} {pc : Piece} (closed : Closed p.board) (hm : Legal p m)
    (hs : p.board m.src = some pc) (col : pc.color = p.turn) (mobile : Mobile m.src pc)
    (reach : Reaches p.board pc m.src m.dst) (brd : (play p m).board = upd p.board m pc) :
    Mobile m.dst pc := by
  have location : home pc.color m.dst := by
    by_contra outside
    rcases mobile.2 with king | ⟨bishop,tint⟩
    · have step : KingStep m.src m.dst := by simpa [Reaches,king] using reach
      rcases king_barrier _ _ _ mobile.1 step outside with blocked | ⟨pawn,att,diff⟩
      · exact hm.1.choose_spec.2.2.1 _ (closed.1 _ _ blocked) col
      · have sentry := closed.1 _ _ pawn
        have old : shield m.dst ≠ m.src := by
          intro eq
          rw [eq,hs] at sentry
          have h := congrArg Piece.kind (Option.some.inj sentry)
          simp [king] at h
        have kingPiece : pc = ⟨p.turn,.king⟩ := by cases pc; simp_all
        apply hm.2
        rw [brd]
        refine ⟨m.dst,by simp [upd,kingPiece],shield m.dst,⟨pc.color.other,.pawn⟩,?_,?_,att⟩
        · simpa [upd,Function.update_of_ne diff,Function.update_of_ne old] using sentry
        · simp [col]
    · simp only [Reaches,bishop] at reach
      exact hm.1.choose_spec.2.2.1 _ (outside_bishop closed mobile.1 tint reach.1 reach.2 outside) col
  refine ⟨location,?_⟩
  rcases mobile.2 with king | ⟨bishop,tint⟩
  · exact Or.inl king
  · simp only [Reaches,bishop] at reach
    exact Or.inr ⟨bishop,(shade_preserved _ _ reach.1).symm.trans tint⟩

theorem closed_next {p : Position} {m : Move} (closed : Closed p.board) (ep : p.enPassant = none)
    (hm : Legal p m) : Closed (play p m).board ∧ (play p m).enPassant = none := by
  obtain ⟨pc,hs,col,mobile,pr,reach,brd⟩ := moving closed ep hm
  have dest := stays closed hm hs col mobile reach brd
  have emptySrc : terrain m.src = none := empty_home _ _ mobile.1
  have emptyDst : terrain m.dst = none := empty_home _ _ dest.1
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro s q hq
    have src : s ≠ m.src := by intro eq; rw [eq,emptySrc] at hq; contradiction
    have dst : s ≠ m.dst := by intro eq; rw [eq,emptyDst] at hq; contradiction
    rw [brd]
    simpa [upd,Function.update_of_ne dst,Function.update_of_ne src] using closed.1 _ _ hq
  · intro s q hq
    rw [brd] at hq
    by_cases dst : s = m.dst
    · subst s
      have eq : pc = q := by simpa [upd] using hq
      exact Or.inr (eq ▸ dest)
    · by_cases src : s = m.src
      · rw [upd,Function.update_of_ne dst,src,Function.update_self] at hq
        contradiction
      · have old : p.board s = some q := by simpa [upd,Function.update_of_ne dst,Function.update_of_ne src] using hq
        exact closed.2 _ _ old
  · have np : p.board m.src ≠ some ⟨p.turn,.pawn⟩ := by
      rw [hs]; intro eq
      have kind := congrArg Piece.kind (Option.some.inj eq)
      rcases mobile.2 with king | ⟨bishop,_⟩ <;> simp_all
    simp [play,np]

theorem dead {p : Position} (closed : Closed p.board) (ep : p.enPassant = none) : Dead p := by
  rintro ⟨q,path,mate⟩
  have keep : Closed q.board ∧ q.enPassant = none := by
    clear mate
    induction path with
    | refl => exact ⟨closed,ep⟩
    | tail _ step ih =>
      obtain ⟨m,hm,rfl⟩ := step
      exact closed_next ih.1 ih.2 hm
  exact no_check keep.1 _ mate.1

#print axioms closed_next
#print axioms dead
end ChessBishopWall
