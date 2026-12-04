import ChessPawnWall

/-! The defender may keep arbitrary non-pawn pieces deep behind the barrier.
They remain fixed while the safe bishop toggles. Opponent moves stay in the
old king/rook/chain-bishop region. This is a strategy invariant. -/
namespace ChessReservedWall
open OMA.S_wp_first_move_advantage_in_chess ChessPawnWall ChessBishopDraw

set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

def home (c : Color) (s : Square) : Prop :=
  match c with | .white => s.2.val < 3+s.1.val%2 | .black => 4+s.1.val%2 < s.2.val
private instance (c : Color) (s : Square) : Decidable (home c s) := by cases c <;> unfold home <;> infer_instance

def NoCastle (p : Position) := ∀ c, p.castleShort c = false ∧ p.castleLong c = false

def chain : Color → Nat | .white => 1 | .black => 0
def deep := ChessPawnWall.home
private instance (c : Color) (s : Square) : Decidable (deep c s) := by unfold deep ChessPawnWall.home; cases c <;> infer_instance

def Mobile (s : Square) (pc : Piece) : Prop :=
  home pc.color s ∧ (pc.kind = .king ∧ deep pc.color s ∨ pc.kind = .rook ∨ (pc.kind = .bishop ∧ shade s = chain pc.color ∧ deep pc.color s))

def Reserved (c : Color) (s : Square) (pc : Piece) :=
  pc.color = c ∧ deep pc.color s ∧ pc.kind ≠ .pawn

def Closed (c : Color) (b : Board) : Prop :=
  (∀ s pc, terrain s = some pc → b s = some pc) ∧
  (∀ s pc, b s = some pc → terrain s = some pc ∨ Mobile s pc ∨ Reserved c s pc) ∧
  ∀ s pc, b s = some pc → pc.color = c → pc.kind ≠ .pawn → deep c s

private instance (a b : Square) : Decidable (KingStep a b) := by unfold KingStep; infer_instance
private instance (a b : Square) : Decidable (RookLine a b) := by unfold RookLine; infer_instance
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
    PawnDiagonal c a t → ¬ deep .white t ∧ ¬ deep .black t ∧ terrain t ≠ some ⟨c.other,.pawn⟩ := by cases c <;> decide

private def partner (i : Fin 8) : Fin 8 := if i.val % 2 = 0 then i+1 else i-1
private def shield (c : Color) (t : Square) : Square :=
  (partner t.1, ⟨(if c = .white then 4 else 3)+(partner t.1).val%2,by split <;> omega⟩)
private def kingShield (t : Square) : Square := (partner t.1,4)
private theorem king_barrier (c : Color) : ∀ a t : Square, deep c a → KingStep a t → ¬ deep c t →
    terrain t = some ⟨c,.pawn⟩ ∨ (terrain (kingShield t) = some ⟨c.other,.pawn⟩ ∧
      PawnDiagonal c.other (kingShield t) t ∧ kingShield t ≠ t) := by cases c <;> decide
private theorem kings_remote (c : Color) : ∀ a t : Square, deep c.other a → deep c t → ¬ KingStep a t := by cases c <;> decide
private theorem pawns_remote (c : Color) : ∀ a t : Square, terrain a = some ⟨c.other,.pawn⟩ →
    deep c t → ¬ PawnDiagonal c.other a t := by cases c <;> decide
private theorem shade_preserved : ∀ a t : Square, BishopLine a t → shade a = shade t := by decide

private theorem rook_barrier (c : Color) : ∀ a t : Square, home c a →
    RookLine a t → ¬ home c t →
    terrain t = some ⟨c,.pawn⟩ ∨ ∃ mid : Square, Between a mid t ∧ terrain mid = some ⟨c,.pawn⟩ := by cases c <;> decide

private theorem bishop_barrier (c : Color) : ∀ a t : Square, home c a →
    shade a = chain c → BishopLine a t → ¬ home c t →
    terrain t = some ⟨c,.pawn⟩ ∨ ∃ mid : Square, Between a mid t ∧ terrain mid = some ⟨c,.pawn⟩ := by
  cases c <;> decide

private theorem outside_bishop {b : Board} {defender : Color} (closed : Closed defender b) {a t : Square} {c : Color}
    (loc : home c a) (colour : shade a = chain c) (diagonal : BishopLine a t) (clear : Clear b a t)
    (out : ¬ home c t) : b t = some ⟨c,.pawn⟩ := by
  rcases bishop_barrier _ _ _ loc colour diagonal out with dst | ⟨mid,between,blocked⟩
  · exact closed.1 _ _ dst
  · have := clear mid between
    rw [closed.1 _ _ blocked] at this
    contradiction

private theorem outside_rook {b : Board} {defender : Color} (closed : Closed defender b) {a t : Square} {c : Color}
    (loc : home c a) (line : RookLine a t) (clear : Clear b a t)
    (out : ¬ home c t) : b t = some ⟨c,.pawn⟩ := by
  rcases rook_barrier _ _ _ loc line out with dst | ⟨mid,between,blocked⟩
  · exact closed.1 _ _ dst
  · have := clear mid between
    rw [closed.1 _ _ blocked] at this
    contradiction

private theorem king_home {b : Board} {defender : Color} (closed : Closed defender b) {k : Square} {c : Color}
    (h : b k = some ⟨c,.king⟩) : deep c k := by
  rcases closed.2.1 _ _ h with pawn | mobile | reserved
  · cases terrain_kind _ _ pawn
  · rcases mobile.2 with ⟨_,loc⟩ | rook | ⟨bishop,_⟩
    · exact loc
    · cases rook
    · cases bishop
  · exact reserved.2.1

private theorem wide_from_deep (c : Color) : ∀ s, deep c s → home c s := by cases c <;> decide
private theorem knights_remote (c : Color) : ∀ a t : Square, deep c.other a → deep c t → ¬ KnightJump a t := by
  cases c <;> unfold KnightJump <;> decide
private theorem diagonal_blocked (c : Color) : ∀ a t : Square, deep c a → deep c.other t → BishopLine a t →
    ∃ mid : Square, Between a mid t ∧ (terrain mid = some ⟨.white,.pawn⟩ ∨ terrain mid = some ⟨.black,.pawn⟩) := by cases c <;> decide
private theorem no_deep_diagonal {b : Board} {d c : Color} (closed : Closed d b)
    {a t : Square} (ha : deep c a) (ht : deep c.other t) (line : BishopLine a t) : ¬ Clear b a t := by
  intro clear
  obtain ⟨mid,between,blocked⟩ := diagonal_blocked c a t ha ht line
  rcases blocked with white | black
  · have standing := closed.1 mid _ white
    rw [clear mid between] at standing
    contradiction
  · have standing := closed.1 mid _ black
    rw [clear mid between] at standing
    contradiction

theorem no_check {b : Board} {defender : Color} (closed : Closed defender b) (c : Color) : ¬ InCheck b c := by
  rintro ⟨k,hk,a,pc,ha,col,hit⟩
  have K := king_home closed hk
  rcases closed.2.1 _ _ ha with pawn | mobile | reserved
  · have kind := terrain_kind _ _ pawn
    have eq : pc = ⟨c.other,.pawn⟩ := by cases pc; simp_all
    subst pc
    exact pawns_remote _ _ _ pawn K hit
  · rcases mobile.2 with ⟨king,kingDeep⟩ | rook | ⟨bishop,tint,bishopDeep⟩
    · simp only [Reaches,king] at hit
      exact kings_remote _ _ _ (col ▸ kingDeep) K hit
    · simp only [Reaches,rook] at hit
      have far : ¬ home pc.color k := by
        cases c <;> simp only [Color.other] at col <;> simp_all [home,deep,ChessPawnWall.home] <;> omega
      have wrong := outside_rook closed mobile.1 hit.1 hit.2 far
      rw [hk] at wrong
      cases congrArg Piece.kind (Option.some.inj wrong)
    · simp only [Reaches,bishop] at hit
      have far : ¬ home pc.color k := by
        cases c <;> simp only [Color.other] at col <;> simp_all [home,deep,ChessPawnWall.home] <;> omega
      have wrong := outside_bishop closed mobile.1 tint hit.1 hit.2 far
      rw [hk] at wrong
      cases congrArg Piece.kind (Option.some.inj wrong)

  · have loc : deep pc.color a := reserved.2.1
    have otherKing : deep pc.color.other k := by rw [col]; cases c <;> exact K
    have rookSafe (line : RookLine a k) (clear : Clear b a k) : False := by
      have far : ¬ home pc.color k := by
        rw [col]
        cases c <;> simp_all [home,deep,ChessPawnWall.home,Color.other] <;> omega
      have wrong := outside_rook closed (wide_from_deep _ _ loc) line clear far
      rw [hk] at wrong
      cases congrArg Piece.kind (Option.some.inj wrong)
    cases kind : pc.kind <;> simp only [Reaches,kind] at hit
    case king => exact kings_remote c a k (col ▸ loc) K (by simpa [Reaches,kind] using hit)
    case queen =>
      rcases hit.1 with line | line
      · exact rookSafe line hit.2
      · exact no_deep_diagonal closed loc otherKing line hit.2
    case rook => exact rookSafe hit.1 hit.2
    case bishop => exact no_deep_diagonal closed loc otherKing hit.1 hit.2
    case knight => exact knights_remote c a k (col ▸ loc) K hit
    case pawn => exact reserved.2.2 kind

private theorem frozen {p : Position} {m : Move} {defender : Color} (closed : Closed defender p.board) (opponent : p.turn ≠ defender) (ep : p.enPassant = none)
    (pa : terrain m.src = some ⟨p.turn,.pawn⟩) : ¬ PawnMove p m := by
  rintro ⟨how,_⟩
  rcases how with ⟨file,rank,empty⟩ | ⟨_,start,_⟩ | ⟨diag,cap | ep'⟩
  · rw [closed.1 _ _ (pawn_forward _ _ _ pa file rank)] at empty
    contradiction
  · exact off_start _ _ pa start
  · obtain ⟨q,hq,col⟩ := cap
    obtain ⟨a,d,no⟩ := pawn_diagonal _ _ _ pa diag
    rcases closed.2.1 _ _ hq with pawn | mobile
    · have eq : q = ⟨p.turn.other,.pawn⟩ := by
        have kind := terrain_kind _ _ pawn
        cases q; simp_all
      exact no (eq ▸ pawn)
    · have same : q.color = defender := by
        have other (a b : Color) : a ≠ b → a.other = b := by cases a <;> cases b <;> decide
        exact col.trans (other _ _ opponent)
      have nonpawn : q.kind ≠ .pawn := by
        rcases mobile with old | reserved
        · rcases old.2 with ⟨kind,_⟩ | kind | ⟨kind,_⟩ <;> simp [kind]
        · exact reserved.2.2
      have loc := closed.2.2 _ _ hq same nonpawn
      have bad : ¬ deep defender m.dst := by cases defender <;> assumption
      exact bad loc

  · rw [ep] at ep'
    contradiction

theorem moving {p : Position} {m : Move} {defender : Color} (closed : Closed defender p.board) (opponent : p.turn ≠ defender) (ep : p.enPassant = none) (rights : NoCastle p)
    (hm : Legal p m) :
    ∃ pc, p.board m.src = some pc ∧ pc.color = p.turn ∧ Mobile m.src pc ∧
      m.promotion = none ∧ Reaches p.board pc m.src m.dst ∧
      (play p m).board = upd p.board m pc := by
  obtain ⟨pc,hs,col,dst,how⟩ := hm.1
  have mobile : Mobile m.src pc := by
    rcases closed.2.1 _ _ hs with pawn | mobile | reserved
    · have kind := terrain_kind _ _ pawn
      have eq : pc = ⟨p.turn,.pawn⟩ := by cases pc; simp_all
      rw [if_pos kind] at how
      exact False.elim (frozen closed opponent ep (eq ▸ pawn) how)
    · exact mobile
    · exact False.elim (opponent (col.symm.trans reserved.1))
  have np : pc.kind ≠ .pawn := by rcases mobile.2 with ⟨h,_⟩ | h | ⟨h,_⟩ <;> simp [h]
  rw [if_neg np] at how
  have reach : Reaches p.board pc m.src m.dst := by
    rcases how.2 with yes | ⟨_,castle | castle⟩
    · exact yes
    · have h := castle.2.2.1
      simp [(rights p.turn).1] at h
    · have h := castle.2.2.1
      simp [(rights p.turn).2] at h
  have kingCannot (i : Fin 8) (step : KingStep m.src m.dst) (src : m.src.1 = 4) (dst : m.dst.1 = i)
      (far : i = 6 ∨ i = 2) : False := by
    have d := step.2.1
    rcases far with rfl | rfl <;> norm_num [fileDist,fileOf,src,dst] at d
  have noShort : ¬(p.board m.src = some ⟨p.turn,.king⟩ ∧ m.src = (4,homeRank p.turn) ∧ m.dst = (6,homeRank p.turn)) := by
    rintro ⟨king,start,finish⟩
    have kind : pc.kind = .king := congrArg Piece.kind (Option.some.inj (hs.symm.trans king))
    exact kingCannot 6 (by simpa [Reaches,kind] using reach) (congrArg Prod.fst start) (congrArg Prod.fst finish) (Or.inl rfl)
  have noLong : ¬(p.board m.src = some ⟨p.turn,.king⟩ ∧ m.src = (4,homeRank p.turn) ∧ m.dst = (2,homeRank p.turn)) := by
    rintro ⟨king,start,finish⟩
    have kind : pc.kind = .king := congrArg Piece.kind (Option.some.inj (hs.symm.trans king))
    exact kingCannot 2 (by simpa [Reaches,kind] using reach) (congrArg Prod.fst start) (congrArg Prod.fst finish) (Or.inr rfl)
  have noPawn : p.board m.src ≠ some ⟨p.turn,.pawn⟩ := by
    rw [hs]; intro h; exact np (congrArg Piece.kind (Option.some.inj h))
  refine ⟨pc,hs,col,mobile,how.1,reach,?_⟩
  simp only [play,if_neg noShort,if_neg noLong,noPawn,false_and,if_false]
  simp [upd,hs,how.1]

theorem stays {p : Position} {m : Move} {pc : Piece} {defender : Color} (closed : Closed defender p.board) (hm : Legal p m)
    (hs : p.board m.src = some pc) (col : pc.color = p.turn) (mobile : Mobile m.src pc)
    (reach : Reaches p.board pc m.src m.dst) (brd : (play p m).board = upd p.board m pc) :
    Mobile m.dst pc := by
  have kingInside (kind : pc.kind = .king) (initialDeep : deep pc.color m.src) : deep pc.color m.dst := by
    by_contra outside
    have step : KingStep m.src m.dst := by simpa [Reaches,kind] using reach
    rcases king_barrier _ _ _ initialDeep step outside with blocked | ⟨pawn,att,diff⟩
    · exact hm.1.choose_spec.2.2.1 _ (closed.1 _ _ blocked) col
    · have sentry := closed.1 _ _ pawn
      have old : kingShield m.dst ≠ m.src := by
        intro eq
        rw [eq,hs] at sentry
        have h := congrArg Piece.kind (Option.some.inj sentry)
        simp [kind] at h
      have kingPiece : pc = ⟨p.turn,.king⟩ := by cases pc; simp_all
      apply hm.2
      rw [brd]
      refine ⟨m.dst,by simp [upd,kingPiece],kingShield m.dst,⟨pc.color.other,.pawn⟩,?_,?_,att⟩
      · simpa [upd,Function.update_of_ne diff,Function.update_of_ne old] using sentry
      · simp [col]
  have wideFromDeep (c : Color) : ∀ s, deep c s → home c s := by cases c <;> decide
  rcases mobile.2 with ⟨king,loc⟩ | rook | ⟨bishop,tint,loc⟩
  · have dest := kingInside king loc
    exact ⟨wideFromDeep _ _ dest,Or.inl ⟨king,dest⟩⟩
  · have here : home pc.color m.dst := by
      by_contra outside
      simp only [Reaches,rook] at reach
      exact hm.1.choose_spec.2.2.1 _ (outside_rook closed mobile.1 reach.1 reach.2 outside) col
    exact ⟨here,Or.inr (Or.inl rook)⟩
  · simp only [Reaches,bishop] at reach
    have here : home pc.color m.dst := by
      by_contra outside
      exact hm.1.choose_spec.2.2.1 _ (outside_bishop closed mobile.1 tint reach.1 reach.2 outside) col
    have destTint := (shade_preserved _ _ reach.1).symm.trans tint
    have destDeep : deep pc.color m.dst := by
      have collapse (c : Color) : ∀ s, home c s → shade s = chain c → deep c s := by cases c <;> decide
      exact collapse _ _ here destTint
    exact ⟨here,Or.inr (Or.inr ⟨bishop,destTint,destDeep⟩)⟩


theorem update_closed {b : Board} {c : Color} {m : Move} {pc : Piece}
    (closed : Closed c b) (src : Mobile m.src pc) (dst : Mobile m.dst pc)
    (defenderSafe : pc.color = c → deep c m.dst) : Closed c (upd b m pc) := by
  have emptyS := empty_home _ _ src.1
  have emptyT := empty_home _ _ dst.1
  constructor
  · intro s q hq
    have ns : s ≠ m.src := by intro eq; rw [eq,emptyS] at hq; contradiction
    have nt : s ≠ m.dst := by intro eq; rw [eq,emptyT] at hq; contradiction
    simpa [upd,Function.update_of_ne nt,Function.update_of_ne ns] using closed.1 _ _ hq
  · constructor
    · intro s q hq
      by_cases target : s = m.dst
      · subst s
        have eq : pc = q := by simpa [upd] using hq
        exact Or.inr (Or.inl (eq ▸ dst))
      · by_cases source : s = m.src
        · rw [upd,Function.update_of_ne target,source,Function.update_self] at hq
          contradiction
        · have was : b s = some q := by simpa [upd,Function.update_of_ne target,Function.update_of_ne source] using hq
          exact closed.2.1 _ _ was
    · intro s q hq colour _
      by_cases target : s = m.dst
      · subst s
        have eq : pc = q := by simpa [upd] using hq
        exact defenderSafe (eq ▸ colour)
      · by_cases source : s = m.src
        · rw [upd,Function.update_of_ne target,source,Function.update_self] at hq
          contradiction
        · have was : b s = some q := by simpa [upd,Function.update_of_ne target,Function.update_of_ne source] using hq
          exact closed.2.2 _ _ was colour (by assumption)

theorem opponent_next {p : Position} {m : Move} {c : Color} (closed : Closed c p.board)
    (opponent : p.turn ≠ c) (ep : p.enPassant = none) (rights : NoCastle p) (hm : Legal p m) :
    Closed c (play p m).board ∧ (play p m).enPassant = none ∧ NoCastle (play p m) ∧
      ∀ s, deep c s → (play p m).board s = p.board s := by
  obtain ⟨pc,hs,col,mobile,pr,reach,brd⟩ := moving closed opponent ep rights hm
  have target := stays closed hm hs col mobile reach brd
  have neq : pc.color ≠ c := fun eq => opponent (col.symm.trans eq)
  have noPawn : p.board m.src ≠ some ⟨p.turn,.pawn⟩ := by
    rw [hs]; intro eq
    have kind := congrArg Piece.kind (Option.some.inj eq)
    rcases mobile.2 with ⟨king,_⟩ | rook | ⟨bishop,_⟩ <;> simp_all
  refine ⟨brd ▸ update_closed closed mobile target (fun eq => False.elim (neq eq)),?_,?_,?_⟩
  · simp [play,noPawn]
  · intro d; simp [play,(rights d).1,(rights d).2]
  · intro s loc
    have disjoint (a b : Color) (ne : a ≠ b) : ∀ s, deep a s → home b s → False := by
      cases a <;> cases b <;> simp_all [deep,ChessPawnWall.home,home] <;> omega
    have ns : s ≠ m.src := by intro eq; exact disjoint _ _ neq.symm _ loc (eq ▸ mobile.1)
    have nt : s ≠ m.dst := by intro eq; exact disjoint _ _ neq.symm _ loc (eq ▸ target.1)
    simp [brd,upd,Function.update_of_ne nt,Function.update_of_ne ns]

def rest (c : Color) : Square := (5,homeRank c)
def swing (c : Color) : Square := (4,if c = .white then 1 else 6)
def Twinkle (c : Color) (b : Board) : Prop :=
  (b (rest c) = some ⟨c,.bishop⟩ ∧ b (swing c) = none) ∨
  (b (swing c) = some ⟨c,.bishop⟩ ∧ b (rest c) = none)

private theorem pairs_deep (c : Color) : deep c (rest c) ∧ deep c (swing c) := by cases c <;> decide
private theorem pairs_mobile (c : Color) : Mobile (rest c) ⟨c,.bishop⟩ ∧ Mobile (swing c) ⟨c,.bishop⟩ := by
  cases c <;> constructor <;> constructor <;> decide
private theorem pairs_distinct (c : Color) : rest c ≠ swing c := by cases c <;> decide

theorem toggle {p : Position} {c : Color} (closed : Closed c p.board) (turn : p.turn = c)
    (pair : Twinkle c p.board) (rights : NoCastle p) :
    ∃ m, Legal p m ∧ Closed c (play p m).board ∧ (play p m).enPassant = none ∧
      NoCastle (play p m) ∧ Twinkle c (play p m).board := by
  have both (a t : Square) (different : a ≠ t) (src : p.board a = some ⟨c,.bishop⟩)
      (dst : p.board t = none) (ms : Mobile a ⟨c,.bishop⟩) (mt : Mobile t ⟨c,.bishop⟩)
      (dt : deep c t) (line : BishopLine a t) (adjacent : ∀ s, ¬ Between a s t) :
      ∃ m, Legal p m ∧ Closed c (play p m).board ∧ (play p m).enPassant = none ∧
        NoCastle (play p m) ∧ ((play p m).board t = some ⟨c,.bishop⟩ ∧ (play p m).board a = none) := by
    let m : Move := ⟨a,t,none⟩
    have brd : (play p m).board = upd p.board m ⟨c,.bishop⟩ := by simp [play,m,src,upd]
    have new := update_closed (m := m) closed ms mt (fun _ => dt)
    have pseudo : PseudoLegal p m := by
      refine ⟨⟨c,.bishop⟩,src,turn.symm,?_,rfl,Or.inl ⟨line,?_⟩⟩
      · intro q hq; rw [dst] at hq; contradiction
      · intro s between; exact False.elim (adjacent s between)
    refine ⟨m,⟨pseudo,by rw [brd,turn]; exact no_check new c⟩,brd ▸ new,?_,?_,?_⟩
    · simp [play,m,src]
    · intro d; simp [play,(rights d).1,(rights d).2]
    · simp [brd,upd,m,different]
  rcases pair with ⟨src,dst⟩ | ⟨src,dst⟩
  · obtain ⟨m,legal,cl,ep,rights,positions⟩ := both (rest c) (swing c) (pairs_distinct c) src dst
      (pairs_mobile c).1 (pairs_mobile c).2 (pairs_deep c).2 (by cases c <;> decide) (by cases c <;> decide)
    exact ⟨m,legal,cl,ep,rights,Or.inr positions⟩
  · obtain ⟨m,legal,cl,ep,rights,positions⟩ := both (swing c) (rest c) (pairs_distinct c).symm src dst
      (pairs_mobile c).2 (pairs_mobile c).1 (pairs_deep c).1 (by cases c <;> decide) (by cases c <;> decide)
    exact ⟨m,legal,cl,ep,rights,Or.inl positions⟩

def Region (c : Color) (g : Game) := Closed c g.pos.board ∧ g.pos.enPassant = none ∧
  NoCastle g.pos ∧ Twinkle c g.pos.board

theorem region_held (c : Color) (n : Nat) (g : Game) (region : Region c g) : ChessBoundedSearch.Held c n g := by
  induction n generalizing g with
  | zero => trivial
  | succ n ih =>
    refine ⟨fun mate _ => no_check region.1 _ mate.1,fun _ => ?_⟩
    split
    · rename_i turn
      obtain ⟨m,hm,cl,ep,rights,pair⟩ := toggle region.1 turn region.2.2.2 region.2.2.1
      exact Or.inr ⟨m,hm,ih (g.next m) ⟨cl,ep,rights,pair⟩⟩
    · rename_i opponent
      intro m hm
      obtain ⟨cl,ep,rights,unchanged⟩ := opponent_next region.1 opponent region.2.1 region.2.2.1 hm
      apply ih (g.next m)
      refine ⟨cl,ep,rights,?_⟩
      have a := unchanged (rest c) (pairs_deep c).1
      have b := unchanged (swing c) (pairs_deep c).2
      simpa only [Twinkle,Game.next,a,b] using region.2.2.2

theorem nonloss {c : Color} {g : Game} (region : Region c g) :
    Guarantees c (ChessBoundedSearch.nonloss c) g :=
  (ChessBoundedSearch.exact_at c g).mpr (region_held c _ g region)

theorem draw {c : Color} {g : Game} (region : Region c g) :
    Guarantees c (fun o => o = .draw) g := by
  induction g using (measure ChessFiniteHorizon.horizon).wf.induction with
  | h g ih =>
    by_cases finished : ∃ o, Ended g o
    · obtain ⟨o,h⟩ := finished
      rcases h with ⟨mate,_⟩ | ⟨nomate,eq,ending⟩
      · exact False.elim (no_check region.1 _ mate.1)
      · exact .ended (Or.inr ⟨nomate,eq,ending⟩) eq
    · have live : ∀ o, ¬ Ended g o := fun o h => finished ⟨o,h⟩
      by_cases turn : g.pos.turn = c
      · obtain ⟨m,hm,cl,ep,rights,pair⟩ := toggle region.1 turn region.2.2.2 region.2.2.1
        exact .move m live turn hm
          (ih (g.next m) (ChessFiniteHorizon.horizon_decreases live hm) ⟨cl,ep,rights,pair⟩)
      · apply Guarantees.reply (goal := fun o => o = .draw) live turn (fun _ => rfl)
        intro m hm
        obtain ⟨cl,ep,rights,unchanged⟩ := opponent_next region.1 turn region.2.1 region.2.2.1 hm
        apply ih (g.next m) (ChessFiniteHorizon.horizon_decreases live hm)
        refine ⟨cl,ep,rights,?_⟩
        have a := unchanged (rest c) (pairs_deep c).1
        have b := unchanged (swing c) (pairs_deep c).2
        simpa only [Twinkle,Game.next,a,b] using region.2.2.2

#print axioms opponent_next
#print axioms toggle
#print axioms nonloss
#print axioms draw
end ChessReservedWall
