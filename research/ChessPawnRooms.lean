import ChessSealedPawns
namespace ChessPawnRooms
open OMA.S_wp_first_move_advantage_in_chess ChessSealedPawns ChessBishopDraw
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

def Fits (F : Shape) (d : Color) (s : Square) (pc : Piece) :=
  F.room pc.color s = true ∧ pc.kind ≠ .pawn ∧ (pc.color = d ∨ pc.kind = .king)
def Closed (F : Shape) (d : Color) (b : Board) :=
  (∀ s pc, F.pawn s = some pc → b s = some pc) ∧
  ∀ s pc, b s = some pc → F.pawn s = some pc ∨ Fits F d s pc

def NoCastle (p : Position) := ∀ c, p.castleShort c = false ∧ p.castleLong c = false
variable {F : Shape} [cert : Correct F]

private theorem empty_room (c : Color) {s : Square} (room : F.room c s = true) : F.pawn s = none := by
  cases eq : F.pawn s with
  | none => rfl
  | some pc =>
    have kind := cert.terrain_pawn s pc eq
    obtain ⟨col,k⟩ := pc
    cases kind
    have center := cert.center col s eq
    cases c <;> simp_all

private theorem disjoint (c : Color) {s : Square} (a : F.room c s = true) : F.room c.other s ≠ true := by
  cases c with
  | white => exact fun b => cert.disjoint b a
  | black => exact cert.disjoint a

private theorem king_room {d c : Color} {b : Board} (closed : Closed F d b)
    {s : Square} (king : b s = some ⟨c,.king⟩) : F.room c s = true := by
  rcases closed.2 s _ king with pawn | fits
  · cases cert.terrain_pawn s _ pawn
  · exact fits.1

theorem no_check {d : Color} {b : Board} (closed : Closed F d b) : ¬ InCheck b d := by
  rintro ⟨k,hk,a,pc,ha,col,hit⟩
  have home := king_room closed hk
  rcases closed.2 a pc ha with pawn | fits
  · have kind := cert.terrain_pawn a pc pawn
    have eq : pc = ⟨d.other,.pawn⟩ := by cases pc; simp_all
    subst pc
    exact cert.pawn_far d a k home pawn hit
  · rcases fits.2.2 with own | king
    · have wrong : d.other = d := col.symm.trans own
      cases d <;> cases wrong
    · exact cert.remote d a k home (col ▸ fits.1) (by simpa [Reaches,king] using hit)

private theorem frozen {d : Color} {p : Position} {m : Move} (closed : Closed F d p.board)
    (ep : p.enPassant = none) (pa : F.pawn m.src = some ⟨p.turn,.pawn⟩) : ¬ PawnMove p m := by
  rintro ⟨how,_⟩
  rcases how with ⟨file,rank,empty⟩ | ⟨_,start,_⟩ | ⟨diag,cap | ep'⟩
  · rw [closed.1 _ _ (cert.forward_block _ _ _ pa file rank)] at empty
    contradiction
  · exact cert.off_start _ _ pa start
  · obtain ⟨q,hq,col⟩ := cap
    obtain ⟨white,black,no⟩ := cert.no_pawn_capture _ _ _ pa diag
    rcases closed.2 _ _ hq with pawn | fits
    · have eq : q = ⟨p.turn.other,.pawn⟩ := by
        have kind := cert.terrain_pawn _ _ pawn
        cases q; simp_all
      exact no (eq ▸ pawn)
    · cases h : q.color with
      | white => exact white (h ▸ fits.1)
      | black => exact black (h ▸ fits.1)
  · rw [ep] at ep'; contradiction

private theorem update_closed {d : Color} {b : Board} {m : Move} {pc : Piece}
    (closed : Closed F d b) (src : Fits F d m.src pc) (dst : Fits F d m.dst pc) : Closed F d (upd b m pc) := by
  have es := empty_room pc.color src.1
  have et := empty_room pc.color dst.1
  constructor
  · intro s q hq
    have ns : s ≠ m.src := by intro eq; rw [eq,es] at hq; contradiction
    have nt : s ≠ m.dst := by intro eq; rw [eq,et] at hq; contradiction
    simpa [upd,Function.update_of_ne nt,Function.update_of_ne ns] using closed.1 s q hq
  · intro s q hq
    by_cases target : s = m.dst
    · subst s
      have eq : pc = q := by simpa [upd] using hq
      exact Or.inr (eq ▸ dst)
    · by_cases source : s = m.src
      · rw [upd,Function.update_of_ne target,source,Function.update_self] at hq
        contradiction
      · apply closed.2 s q
        simpa [upd,Function.update_of_ne target,Function.update_of_ne source] using hq

private theorem moving {d : Color} {p : Position} {m : Move} (closed : Closed F d p.board)
    (other : p.turn ≠ d) (ep : p.enPassant = none) (rights : NoCastle p) (hm : Legal p m) :
    p.board m.src = some ⟨p.turn,.king⟩ ∧ m.promotion = none ∧ KingStep m.src m.dst := by
  obtain ⟨pc,hs,col,dst,how⟩ := hm.1
  have fits : Fits F d m.src pc := by
    rcases closed.2 _ _ hs with pawn | fits
    · have kind := cert.terrain_pawn _ _ pawn
      have eq : pc = ⟨p.turn,.pawn⟩ := by cases pc; simp_all
      rw [if_pos kind] at how
      exact False.elim (frozen closed ep (eq ▸ pawn) how)
    · exact fits
  have king : pc.kind = .king := fits.2.2.resolve_left (fun eq => other (col.symm.trans eq))
  have eq : pc = ⟨p.turn,.king⟩ := by cases pc; simp_all
  subst pc
  simp only [reduceCtorEq,if_false] at how
  refine ⟨hs,how.1,?_⟩
  rcases how.2 with reach | ⟨_,short | long⟩
  · exact reach
  · have wrong := short.2.2.1; simp [(rights p.turn).1] at wrong
  · have wrong := long.2.2.1; simp [(rights p.turn).2] at wrong

private theorem stays {d : Color} {p : Position} {a t : Square} (closed : Closed F d p.board)
    (hk : p.board a = some ⟨p.turn,.king⟩) (step : KingStep a t) (hm : Legal p ⟨a,t,none⟩) :
    F.room p.turn t = true := by
  by_contra outside
  have here := king_room closed hk
  rcases cert.barrier p.turn a t here step outside with blocked | ⟨pawn,att,diff⟩
  · exact hm.1.choose_spec.2.2.1 _ (closed.1 _ _ blocked) rfl
  · have sentry := closed.1 _ _ pawn
    have old : F.shield p.turn t ≠ a := by
      intro eq; rw [eq,hk] at sentry
      cases congrArg Piece.kind (Option.some.inj sentry)
    apply hm.2
    rw [ChessBishopDraw.king_board hk step]
    exact ⟨t,by simp [upd],F.shield p.turn t,⟨p.turn.other,.pawn⟩,
      by simpa [upd,Function.update_of_ne diff,Function.update_of_ne old] using sentry,rfl,att⟩

theorem opponent_next {d : Color} {p : Position} {m : Move} (closed : Closed F d p.board)
    (other : p.turn ≠ d) (ep : p.enPassant = none) (rights : NoCastle p) (hm : Legal p m) :
    Closed F d (play p m).board ∧ (play p m).enPassant = none ∧ NoCastle (play p m) ∧
      ∀ s, F.room d s = true → (play p m).board s = p.board s := by
  obtain ⟨hk,pr,step⟩ := moving closed other ep rights hm
  rcases m with ⟨a,t,prom⟩
  change prom = none at pr
  subst prom
  have hs := king_room closed hk
  have ht := stays closed hk step hm
  have brd := ChessBishopDraw.king_board hk step
  have fs : Fits F d a ⟨p.turn,.king⟩ := ⟨hs,by simp,Or.inr rfl⟩
  have ft : Fits F d t ⟨p.turn,.king⟩ := ⟨ht,by simp,Or.inr rfl⟩
  refine ⟨brd ▸ update_closed closed fs ft,?_,?_,?_⟩
  · simp [play,hk]
  · intro c; simp [play,(rights c).1,(rights c).2]
  · intro s room
    have remote : F.room p.turn s ≠ true := by
      have opposite (x y : Color) (ne : x ≠ y) : x = y.other := by cases x <;> cases y <;> simp_all [Color.other]
      have eq := opposite p.turn d other
      rw [eq]; exact disjoint d room
    have ns : s ≠ a := by intro eq; exact remote (eq ▸ hs)
    have nt : s ≠ t := by intro eq; exact remote (eq ▸ ht)
    simp [brd,upd,Function.update_of_ne nt,Function.update_of_ne ns]

def rest (c : Color) : Square := (5,homeRank c)
def swing (c : Color) : Square := (4,if c = .white then 1 else 6)
def Twinkle (c : Color) (b : Board) :=
  (b (rest c) = some ⟨c,.bishop⟩ ∧ b (swing c) = none) ∨
  (b (swing c) = some ⟨c,.bishop⟩ ∧ b (rest c) = none)
def PairInside (F : Shape) (c : Color) := F.room c (rest c) = true ∧ F.room c (swing c) = true

theorem toggle {d : Color} {p : Position} (closed : Closed F d p.board) (turn : p.turn = d)
    (pair : PairInside F d) (twinkle : Twinkle d p.board) (rights : NoCastle p) :
    ∃ m, Legal p m ∧ Closed F d (play p m).board ∧ (play p m).enPassant = none ∧
      NoCastle (play p m) ∧ Twinkle d (play p m).board := by
  have both (a t : Square) (distinct : a ≠ t) (src : p.board a = some ⟨d,.bishop⟩)
      (dst : p.board t = none) (ra : F.room d a = true) (rt : F.room d t = true)
      (line : BishopLine a t) (adjacent : ∀ s, ¬ Between a s t) :
      ∃ m, Legal p m ∧ Closed F d (play p m).board ∧ (play p m).enPassant = none ∧
        NoCastle (play p m) ∧ ((play p m).board t = some ⟨d,.bishop⟩ ∧ (play p m).board a = none) := by
    let m : Move := ⟨a,t,none⟩
    have brd : (play p m).board = upd p.board m ⟨d,.bishop⟩ := by simp [play,m,src,upd]
    have next := update_closed (m := m) (pc := ⟨d,.bishop⟩) closed ⟨ra,by simp,Or.inl rfl⟩ ⟨rt,by simp,Or.inl rfl⟩
    have pseudo : PseudoLegal p m := by
      refine ⟨⟨d,.bishop⟩,src,turn.symm,?_,rfl,Or.inl ⟨line,?_⟩⟩
      · intro q hq; rw [dst] at hq; contradiction
      · intro s between; exact False.elim (adjacent s between)
    refine ⟨m,⟨pseudo,by rw [brd,turn]; exact no_check next⟩,brd ▸ next,?_,?_,?_⟩
    · simp [play,m,src]
    · intro c; simp [play,(rights c).1,(rights c).2]
    · simp [brd,upd,m,distinct]
  rcases twinkle with ⟨src,dst⟩ | ⟨src,dst⟩
  · obtain ⟨m,hm,cl,ep,rights,positions⟩ := both (rest d) (swing d) (by cases d <;> decide) src dst
      pair.1 pair.2 (by cases d <;> decide) (by cases d <;> decide)
    exact ⟨m,hm,cl,ep,rights,Or.inr positions⟩
  · obtain ⟨m,hm,cl,ep,rights,positions⟩ := both (swing d) (rest d) (by cases d <;> decide) src dst
      pair.2 pair.1 (by cases d <;> decide) (by cases d <;> decide)
    exact ⟨m,hm,cl,ep,rights,Or.inl positions⟩

def Region (F : Shape) (c : Color) (g : Game) := Closed F c g.pos.board ∧ g.pos.enPassant = none ∧
  NoCastle g.pos ∧ PairInside F c ∧ Twinkle c g.pos.board

theorem held (c : Color) (n : Nat) (g : Game) (region : Region F c g) : ChessBoundedSearch.Held c n g := by
  induction n generalizing g with
  | zero => trivial
  | succ n ih =>
    refine ⟨fun mate turn => no_check region.1 (turn ▸ mate.1),fun _ => ?_⟩
    split
    · rename_i turn
      obtain ⟨m,hm,cl,ep,rights,pair⟩ := toggle region.1 turn region.2.2.2.1 region.2.2.2.2 region.2.2.1
      exact Or.inr ⟨m,hm,ih (g.next m) ⟨cl,ep,rights,region.2.2.2.1,pair⟩⟩
    · rename_i other
      intro m hm
      obtain ⟨cl,ep,rights,unchanged⟩ := opponent_next region.1 other region.2.1 region.2.2.1 hm
      apply ih (g.next m)
      refine ⟨cl,ep,rights,region.2.2.2.1,?_⟩
      have a := unchanged (rest c) region.2.2.2.1.1
      have b := unchanged (swing c) region.2.2.2.1.2
      simpa only [Twinkle,Game.next,a,b] using region.2.2.2.2

theorem nonloss {c : Color} {g : Game} (region : Region F c g) :
    Guarantees c (ChessBoundedSearch.nonloss c) g :=
  (ChessBoundedSearch.exact_at c g).mpr (held c _ g region)

#print axioms no_check
#print axioms opponent_next
#print axioms toggle
#print axioms nonloss
end ChessPawnRooms
